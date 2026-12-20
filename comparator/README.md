# Comparator Verification

This directory contains the `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and Lake configuration (`lakefile.toml`) for checking that the solution library `BSDCharP` proves the exact theorem statements in `Challenge.lean` using only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

To run the comparison, copy `comparator/Challenge.lean`, `comparator/lakefile.toml`, and `comparator/comparator.json` into the `lean/` directory and run from `lean/` with no positional arguments:

```bash
lake comparator
lake comparator --paranoid
```

For standalone NanoDa 0.4.32 verification, configure `external_kernels.nanoda` in the run configuration to point to the `nanoda_bin` 0.4.32 binary with `enable_nanoda` omitted or set to `false`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
