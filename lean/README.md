# Reproducing the proof

Use Windows x64, Python 3.11 or newer, Git and elan with the default toolchain directory. From this directory in PowerShell run:

```powershell
elan toolchain install leanprover/lean4:v4.38.0-rc1
lake update
lake exe cache get
python -X utf8 -B audit.py
```

The Lake file pins Mathlib. Lake fetches dependencies only. The Python driver compiles the 23 modules in order with Lean, checks printed axiom lists and exports the dependency closure of 12 main entries to leanchecker. Look for CLEAN OK and REPLAY OK. Keep Python assertions enabled. A clean-* directory holds logs and audit.json. The only permitted axioms are propext, Classical.choice and Quot.sound. FOUR_PACKAGES may point to an existing compatible Lake packages directory instead of fetching dependencies. The release was tested with this cache option.

Result.lean contains conjecture_one, four_balls, maximum_two, attained and dimension_one. Semantics.lean relates the orders to intersections on parametrized lines. The separately audited supplement/Bridge.lean adds six cross-checks including all_radii. It is outside the 23-module driver. To check it after a successful build in the same PowerShell session:

```powershell
$build = (Get-ChildItem -Directory clean-* | Sort-Object LastWriteTime -Descending | Select-Object -First 1).FullName
$packages = if ($env:FOUR_PACKAGES) { $env:FOUR_PACKAGES } else { ".lake/packages" }
$env:LEAN_PATH = (@($build) + @(Get-ChildItem $packages -Directory | ForEach-Object { Join-Path $_.FullName '.lake/build/lib/lean' })) -join ';'
lean -s65536 -DmaxRecDepth=16384 -DautoImplicit=false supplement/Bridge.lean
```

Optional regeneration in a disposable copy: run python -X utf8 generate.py from this directory. It reads ../trees.txt and rewrites TreeI.lean and TreeII.lean. Re-run audit.py to check the generated proof. The bundled sources need no regeneration.
