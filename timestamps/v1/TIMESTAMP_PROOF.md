# Cryptographic Timestamp Proof — paper_bsd-rank-tate-shafarevich-positive-characteristic (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_bsd-rank-tate-shafarevich-positive-characteristic (v1)`
- **Proof Package Generated:** `2026-12-20 13:42:06 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `265c4e4b27c81c1d5bf7febf984ad7ce152ae2e1f8f8cc9e03b05017b127fbb6`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-20 13:41:59 UTC** (signed by DigiCert, serial `0x86810DFBCBA9239AEF80AE744342DB62`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-20 13:42 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `bsd_rank_tate_shafarevich_positive_characteristic_v1.pdf` | 561,641 | `32ce337aa876db4c24f3dddec4242a520ae3a61c21bafd9cf000754d54cc07b9` |
| `bsd_rank_tate_shafarevich_positive_characteristic_v1_source.zip` | 19,605 | `070b059519e41e23d0432295897cf6ea06f67f1d02d430bdc11e1a7505133fdd` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `265c4e4b27c81c1d5bf7febf984ad7ce152ae2e1f8f8cc9e03b05017b127fbb6`) at **`2026-12-20 13:41:59 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `bsd_rank_tate_shafarevich_positive_characteristic_v1.pdf.tsr` certifies `bsd_rank_tate_shafarevich_positive_characteristic_v1.pdf` (SHA-256 `32ce337aa876db4c24f3dddec4242a520ae3a61c21bafd9cf000754d54cc07b9`) at **`2026-12-20 13:41:59 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `265c4e4b27c81c1d5bf7febf984ad7ce152ae2e1f8f8cc9e03b05017b127fbb6`) — **Pending Bitcoin confirmation — submitted 2026-12-20 13:42 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `bsd_rank_tate_shafarevich_positive_characteristic_v1.pdf.ots` certifies `bsd_rank_tate_shafarevich_positive_characteristic_v1.pdf` (SHA-256 `32ce337aa876db4c24f3dddec4242a520ae3a61c21bafd9cf000754d54cc07b9`) — **Pending Bitcoin confirmation — submitted 2026-12-20 13:42 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25453037
- **GitHub:** https://github.com/david44hello/paper_bsd-rank-tate-shafarevich-positive-characteristic/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25453037`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_bsd-rank-tate-shafarevich-positive-characteristic/tree/v1`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_bsd-rank-tate-shafarevich-positive-characteristic`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `bsd_rank_tate_shafarevich_positive_characteristic_v1.pdf` and `bsd_rank_tate_shafarevich_positive_characteristic_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
