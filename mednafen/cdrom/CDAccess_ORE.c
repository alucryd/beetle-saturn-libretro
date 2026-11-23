/* Mednafen - Multi-system Emulator
 *
 * This program is free software; you can redistribute it and/or modify
 * it under the terms of the GNU General Public License as published by
 * the Free Software Foundation; either version 2 of the License, or
 * (at your option) any later version.
 *
 * This program is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 * GNU General Public License for more details.
 *
 * You should have received a copy of the GNU General Public License
 * along with this program; if not, write to the Free Software
 * Foundation, Inc., 59 Temple Place, Suite 330, Boston, MA  02111-1307  USA
 */

/* An ORE read through libsmelt, as the CUE it was made from reads through
 * CDAccess_Image: the same tracks at the same LBAs, the same sectors, and
 * a pregap the files do not hold synthesized as CDAccess_Image does.
 *
 * libsmelt gives whole 2352-byte sectors by LBA across the tracks, and the
 * track list. Its audio is the disc's, little-endian, as this core's
 * sector buffers hold it on any host. The ingot is only read from
 * Read_Raw_Sector, which cdromif calls from one thread at a time;
 * Fast_Read_Raw_PW_TSRE and Read_TOC use the tables built at open. */

#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <boolean.h>

#include <libretro.h>

#include "CDAccess.h"
#include "CDAccess_ORE.h"
#include "CDUtility.h"

#include <smelt.h>

extern retro_log_printf_t log_cb;

enum
{
   DI_FORMAT_AUDIO     = 0x00,
   DI_FORMAT_MODE1_RAW = 0x02,
   DI_FORMAT_MODE2_RAW = 0x06
};

struct ore_track
{
   int32_t  LBA;
   uint32_t DIFormat;
   uint8_t  subq_control;
   int32_t  pregap;    /* before the held pregap: a PREGAP the files lack */
   int32_t  pregap_dv; /* held: INDEX 00 to INDEX 01 */
   int32_t  sectors;   /* INDEX 01 to the track's end */
};

struct CDAccess_ORE
{
   CDAccess         base;
   smelt_ingot     *ingot;

   int32_t          FirstTrack;
   int32_t          LastTrack;
   int32_t          total_sectors;
   uint8_t          disc_type;
   struct ore_track Tracks[100];
   TOC              toc;
};

/* As CDAccess_Image_MakeSubPQ, a track's only index its INDEX 01: ORs the
 * P and Q this LBA generates into SubPWBuf, and returns its track, or -1
 * for an LBA no track covers. */
static int32_t CDAccess_ORE_MakeSubPQ(const struct CDAccess_ORE *self,
      int32_t lba, uint8_t *SubPWBuf)
{
   uint8_t                 buf[0xC];
   int32_t                 track;
   uint32_t                lba_relative;
   uint32_t                ma, sa, fa;
   uint32_t                m, s, f;
   uint8_t                 pause_or = 0x00;
   uint8_t                 control;
   const struct ore_track *t = NULL;
   int                     j;

   for (track = self->FirstTrack; track <= self->LastTrack; track++)
   {
      t = &self->Tracks[track];
      if (lba >= (t->LBA - t->pregap_dv - t->pregap)
            && lba < (t->LBA + t->sectors))
         break;
   }

   if (track > self->LastTrack)
      return -1;

   if (lba < t->LBA)
      lba_relative = t->LBA - 1 - lba;
   else
      lba_relative = lba - t->LBA;

   f = (lba_relative % 75);
   s = ((lba_relative / 75) % 60);
   m = (lba_relative / 75 / 60);

   fa = (lba + 150) % 75;
   sa = ((lba + 150) / 75) % 60;
   ma = ((lba + 150) / 75 / 60);

   control = t->subq_control;

   /* Pause bit set in pre/postgap. */
   if (lba < t->LBA || lba >= t->LBA + t->sectors)
      pause_or = 0x80;

   /* Pregap between audio and data track. */
   if ((int32_t)lba - t->LBA < -150
         && (t->subq_control & SUBQ_CTRLF_DATA)
         && self->FirstTrack < track
         && !(self->Tracks[track - 1].subq_control & SUBQ_CTRLF_DATA))
      control = self->Tracks[track - 1].subq_control;

   memset(buf, 0, 0xC);
   buf[0] = 0x1 | (control << 4);
   buf[1] = U8_to_BCD(track);
   buf[2] = U8_to_BCD(lba < t->LBA ? 0x00 : 0x01);
   buf[3] = U8_to_BCD(m);
   buf[4] = U8_to_BCD(s);
   buf[5] = U8_to_BCD(f);
   buf[6] = 0;
   buf[7] = U8_to_BCD(ma);
   buf[8] = U8_to_BCD(sa);
   buf[9] = U8_to_BCD(fa);

   subq_generate_checksum(buf);

   for (j = 0; j < 96; j++)
      SubPWBuf[j] |= (((buf[j >> 3] >> (7 - (j & 0x7))) & 1) ? 0x40 : 0x00)
                     | pause_or;

   return track;
}

static bool CDAccess_ORE_Read_Raw_Sector(CDAccess *base, uint8_t *buf,
      int32_t lba)
{
   struct CDAccess_ORE    *self = (struct CDAccess_ORE *)base;
   const struct ore_track *ct;
   int32_t                 track;

   if (lba >= self->total_sectors)
   {
      uint8_t mode = self->disc_type == DISC_TYPE_CD_XA ? 0x02 : 0x01;

      if (self->Tracks[self->LastTrack].DIFormat == DI_FORMAT_MODE1_RAW)
         mode = 0x01;
      else if (self->Tracks[self->LastTrack].DIFormat == DI_FORMAT_MODE2_RAW)
         mode = 0x02;
      synth_leadout_sector_lba(mode, &self->toc, lba, buf);
      return true;
   }

   memset(buf + 2352, 0, 96);
   track = CDAccess_ORE_MakeSubPQ(self, lba, buf + 2352);
   if (track < 0)
      return false;
   ct = &self->Tracks[track];

   /* A pregap the files do not hold */
   if (lba < (ct->LBA - ct->pregap_dv) || lba >= (ct->LBA + ct->sectors))
   {
      const struct ore_track *et = ct;

      if (lba - ct->LBA < -150 && (ct->subq_control & SUBQ_CTRLF_DATA)
            && self->FirstTrack < track
            && !(self->Tracks[track - 1].subq_control & SUBQ_CTRLF_DATA))
         et = &self->Tracks[track - 1];

      memset(buf, 0, 2352);
      if (et->DIFormat == DI_FORMAT_MODE1_RAW)
         encode_mode1_sector(lba + 150, buf);
      else if (et->DIFormat == DI_FORMAT_MODE2_RAW)
      {
         buf[12 +  6] = 0x20;
         buf[12 + 10] = 0x20;
         encode_mode2_form2_sector(lba + 150, buf);
      }
      return true;
   }

   if (smelt_read_sectors(self->ingot, (uint32_t)lba, 1, buf) != SMELT_OK)
   {
      log_cb(RETRO_LOG_ERROR, "[ORE] sector %d: %s\n", (int)lba,
            smelt_last_error());
      memset(buf, 0, 2352 + 96);
      return false;
   }
   return true;
}

static bool CDAccess_ORE_Fast_Read_Raw_PW_TSRE(CDAccess *base,
      uint8_t *pwbuf, int32_t lba)
{
   struct CDAccess_ORE *self = (struct CDAccess_ORE *)base;

   if (lba >= self->total_sectors)
   {
      subpw_synth_leadout_lba(&self->toc, lba, pwbuf);
      return true;
   }

   /* No subchannel held: it is all synthesized */
   memset(pwbuf, 0, 96);
   return CDAccess_ORE_MakeSubPQ(self, lba, pwbuf) >= 0;
}

static bool CDAccess_ORE_Read_TOC(CDAccess *base, TOC *toc)
{
   *toc = ((struct CDAccess_ORE *)base)->toc;
   return true;
}

static void CDAccess_ORE_destroy(CDAccess *base)
{
   struct CDAccess_ORE *self = (struct CDAccess_ORE *)base;
   smelt_close(self->ingot);
   free(self);
}

/* The tracks libsmelt gives, as CDAccess_Image lays a CUE's out, and the
 * TOC as CDAccess_Image_GenerateTOC makes it. */
static bool CDAccess_ORE_Tracks(struct CDAccess_ORE *self)
{
   size_t  count = 0;
   size_t  i;
   int32_t end   = 0;

   if (smelt_track_count(self->ingot, &count) != SMELT_OK || count == 0
         || count > 99)
   {
      log_cb(RETRO_LOG_ERROR, "[ORE] not a CD\n");
      return false;
   }

   self->disc_type = DISC_TYPE_CDDA_OR_M1;
   for (i = 0; i < count; i++)
   {
      smelt_track       st;
      struct ore_track *t;
      int32_t           start;

      if (smelt_track_at(self->ingot, i, &st) != SMELT_OK)
      {
         log_cb(RETRO_LOG_ERROR, "[ORE] %s\n", smelt_last_error());
         return false;
      }
      start = (int32_t)st.lba - (int32_t)st.pregap;
      if (st.number < 1 || st.number > 99 || st.high_density
            || (i > 0 && st.number != self->LastTrack + 1) || start < end)
      {
         log_cb(RETRO_LOG_ERROR, "[ORE] track %u is not a Saturn disc's\n",
               (unsigned)st.number);
         return false;
      }

      t               = &self->Tracks[st.number];
      t->LBA          = (int32_t)st.lba;
      t->pregap_dv    = (int32_t)st.pregap;
      t->pregap       = start - end;
      t->sectors      = (int32_t)st.sectors;
      /* Its cue sheet's FLAGS, and its data bit */
      t->subq_control = st.control;
      switch (st.mode)
      {
         case SMELT_TRACK_AUDIO:
            t->DIFormat = DI_FORMAT_AUDIO;
            break;
         case SMELT_TRACK_MODE1:
            t->DIFormat = DI_FORMAT_MODE1_RAW;
            break;
         default:
            t->DIFormat     = DI_FORMAT_MODE2_RAW;
            self->disc_type = DISC_TYPE_CD_XA;
            break;
      }

      if (i == 0)
         self->FirstTrack = st.number;
      self->LastTrack = st.number;
      end             = t->LBA + t->sectors;
   }
   self->total_sectors = end;

   TOC_Clear(&self->toc);
   self->toc.first_track = self->FirstTrack;
   self->toc.last_track  = self->LastTrack;
   self->toc.disc_type   = self->disc_type;
   for (i = self->FirstTrack; i <= (size_t)self->LastTrack; i++)
   {
      self->toc.tracks[i].lba     = self->Tracks[i].LBA;
      self->toc.tracks[i].adr     = ADR_CURPOS;
      self->toc.tracks[i].control = self->Tracks[i].subq_control;
      self->toc.tracks[i].valid   = true;
   }
   self->toc.tracks[100].lba     = self->total_sectors;
   self->toc.tracks[100].adr     = ADR_CURPOS;
   self->toc.tracks[100].control = self->Tracks[self->LastTrack].subq_control;
   self->toc.tracks[100].valid   = true;
   return true;
}

CDAccess *CDAccess_ORE_New(const char *path, bool image_memcache)
{
   struct CDAccess_ORE *self =
      (struct CDAccess_ORE *)calloc(1, sizeof(*self));
   struct smelt_open_opts opts = { 0 };

   if (!self)
      return NULL;

   /* The memcache option: the whole ORE in memory, decoded on demand */
   opts.precache = image_memcache ? 1 : 0;

   /* shortcut: opened by path, not through the frontend's VFS, as
    * libsmelt reads files itself; a VFS-only frontend needs a reader
    * callback in its ABI */
   if (smelt_open(path, &opts, &self->ingot) != SMELT_OK)
   {
      log_cb(RETRO_LOG_ERROR, "[ORE] \"%s\": %s\n", path, smelt_last_error());
      free(self);
      return NULL;
   }
   if (!CDAccess_ORE_Tracks(self))
   {
      CDAccess_ORE_destroy(&self->base);
      return NULL;
   }

   self->base.Read_Raw_Sector       = CDAccess_ORE_Read_Raw_Sector;
   self->base.Fast_Read_Raw_PW_TSRE = CDAccess_ORE_Fast_Read_Raw_PW_TSRE;
   self->base.Read_TOC              = CDAccess_ORE_Read_TOC;
   self->base.destroy               = CDAccess_ORE_destroy;
   return &self->base;
}
