# Cryptographic Timestamp Proof — paper_bsd-rank-tate-shafarevich-positive-characteristic (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_bsd-rank-tate-shafarevich-positive-characteristic (v2)`
- **Proof Package Generated:** `2026-12-20 14:25:39 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `db26b70a06424abee180d1be6f6e85b2f682cbf1a947057c229f27994ec3c7ab`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-20 14:25:32 UTC** (signed by DigiCert, serial `0xF96C84C653CF91E8D516816D1E383CB6`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-20 14:25 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `bsd_rank_tate_shafarevich_positive_characteristic_v2.pdf` | 563,090 | `dde5895072b23983b7a5c142d920886923bc8e2fa280e4c5eaa760033106c967` |
| `bsd_rank_tate_shafarevich_positive_characteristic_v2_source.zip` | 19,693 | `42ce9432c0f64ebc2f6a90cbbbfc1850a6294bcdc98b3ec5af92d7399a986b37` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `db26b70a06424abee180d1be6f6e85b2f682cbf1a947057c229f27994ec3c7ab`) at **`2026-12-20 14:25:32 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `bsd_rank_tate_shafarevich_positive_characteristic_v2.pdf.tsr` certifies `bsd_rank_tate_shafarevich_positive_characteristic_v2.pdf` (SHA-256 `dde5895072b23983b7a5c142d920886923bc8e2fa280e4c5eaa760033106c967`) at **`2026-12-20 14:25:32 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `db26b70a06424abee180d1be6f6e85b2f682cbf1a947057c229f27994ec3c7ab`) — **Pending Bitcoin confirmation — submitted 2026-12-20 14:25 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `bsd_rank_tate_shafarevich_positive_characteristic_v2.pdf.ots` certifies `bsd_rank_tate_shafarevich_positive_characteristic_v2.pdf` (SHA-256 `dde5895072b23983b7a5c142d920886923bc8e2fa280e4c5eaa760033106c967`) — **Pending Bitcoin confirmation — submitted 2026-12-20 14:25 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25454103
- **GitHub:** https://github.com/david44hello/paper_bsd-rank-tate-shafarevich-positive-characteristic/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25454103`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_bsd-rank-tate-shafarevich-positive-characteristic/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_bsd-rank-tate-shafarevich-positive-characteristic`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `bsd_rank_tate_shafarevich_positive_characteristic_v2.pdf` and `bsd_rank_tate_shafarevich_positive_characteristic_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
