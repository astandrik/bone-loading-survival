# Reproduce the numbers

Run commands from a fresh copy of this package. No network, installation, server or account is used by the replay. All generated tables go into a temporary directory. Python assertions must be enabled. The input is [a frequency projection](inputs/ages.csv). The [source inventory](inputs/sources.json) identifies the exact public files, cells, groups and checksums. The original workbook and publisher figure are external.

```sh
python3 -B replay.py
```

This standard-library run rebuilds the deterministic tables, compares them byte for byte, checks all saved timing certificates, the two sets of power bounds, the formal input projections, and small exhaustive controls. It omits the bootstrap, scientific libraries and optional language runtimes. Two files, `anchor.csv` and `anchor_certificate.csv`, are input certificates for this mode. The replay checks their mathematics. It does not regenerate a particular optimal permutation. The sheet reader accepts either the [Data S1 archive](https://ars.els-cdn.com/content/image/1-s2.0-S155041312600433X-mmc2.zip) or its exact workbook member without changing it.

For the full run set the variables below to the actual local files. `DATA` is the archive or workbook, `READER` is Python with openpyxl, `SCIENCE` is Python with NumPy and SciPy, `RSCRIPT` is the Rscript executable with survival available and `LEAN_SDK` is the installation directory of Lean 4.37.1 containing both `bin/lean` and `bin/leanchecker`.

```sh
python3 -B replay.py --source "$DATA" --reader "$READER" \
  --science "$SCIENCE" --r "$RSCRIPT" --lean "$LEAN_SDK"
```

The source, science and Lean groups of options may be used separately. The second reader requires the source, and the R comparisons need the bootstrap table rebuilt by the science option. The full numerical run compares 51 rebuilt CSVs with the saved versions and independently solves all 100 critical-fraction problems. The two input certificates are assessed by value, feasibility and tightness. The saved shared-plan dual is also checked directly. Tied assignments can differ between versions of a solver.

An optional real-arithmetic check is independent of the Lean integer formalization.

```sh
z3 -smt2 verification/prices.smt2
z3 -smt2 verification/negative_ratio.smt2
```

The first command should return `unsat`, `unsat`, `sat`, `sat`. The first two formulas seek violations of the two price inequalities over real ages and shifts. The last two lower the penalties by one day to give negative controls. The second command tests the negative share for males. Its expected answers are `unsat` and `sat`.

### Rebuild the document

The TeX master is [paper.tex](paper.tex). Use a copy of the directory to regenerate the four figures. Figure production needs Matplotlib and NumPy. An exact copy of the OpenResearch figure utility is included under its [original MIT terms](NOTICE.md).

```sh
"$SCIENCE" -B code/figures.py
tectonic --untrusted -C paper.tex
```

The Tectonic command uses the local TeX cache. The included PDF figures suffice for typesetting without Python. The main replay does not depend on TeX or the drawing libraries.

### Tested environment

The full replay used CPython 3.14.7, a separate CPython 3.12.14 with openpyxl 3.1.5 for the second reader, CPython 3.13.18 with NumPy 2.4.6 and SciPy 1.17.1 for the numerical checks, R 4.6.2 with survival 3.8-12, and Lean 4.37.1 with leanchecker. Matplotlib 3.11.2, Tectonic 0.17.0 and Z3 4.16.0 are used separately. For the optional Python libraries see [requirements.txt](requirements.txt). Use the TeX cache flag `-C` only with a populated cache.

### Verify package integrity

```sh
shasum -a 256 -c SHA256SUMS
```

Do this before locally rebuilding the figures. The manifest covers the files in the source distribution except itself. PDF generation can vary with fonts and rendering metadata. See the [evidence map](EVIDENCE.md) for numerical comparisons and [formal scope](FORMAL-SCOPE.md) for proof boundaries. The SHA-256 in [the source map](verification/statement_map.json) refers to the public manuscript PDF, which is separate from this software distribution.
