# Verification record

Run the checks in this directory. The repository root also contains an earlier, separate Lean project.

| Check | Result |
| --- | --- |
| Toolchain | Lean 4.8.0, mathlib `b5eba595428809e96f3ed113bc7ba776c5f801ac`, Python 3.12.11 |
| `lake build` | 45 project modules and the library entry point built without warnings |
| `lake env lean MainChecks.lean` | [Eight main theorem types and axiom checks](verification/main-lean.txt) |
| `python3 audit.py` | [283 named theorem dependencies checked](verification/axioms.txt) |
| `python3 check.py` | [2,400 exact laws, 4,800 strict comparisons and the worked example](verification/example.txt) |
| Paper | 10 pages, built twice with pdfLaTeX and checked for unresolved references and overfull boxes |

The project modules were built from source with the pinned third-party dependencies available locally. The 44 modules through the signed-sum theorem were compiled with an empty project build directory. The final inversion module and the library entry point were then built on those artifacts. The complete audit covers the final import graph.

The audit allows only `propext`, `Classical.choice` and `Quot.sound`. It checks the declarations enumerated by [audit_list.py](audit_list.py) and rejects proof placeholders or extra axioms in project sources. The main results quantify over real slopes and arbitrary Borel probability measures. The Python check exercises a finite set of exact rational examples separately.

Formal verification concerns the statements and definitions in Lean. It cannot establish historical priority, guarantee a particular statistical estimator or rule out discrepancies in the accompanying prose. The [paper](paper.pdf) gives the model, the mathematical derivation and the limits of the claims.

To check the distributed files on a system with GNU coreutils, run `sha256sum -c SHA256SUMS`. The manifest covers the project sources, explanatory files, verification outputs and paper. It excludes itself and local build products.
