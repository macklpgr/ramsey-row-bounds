# Checking the release

The proof uses Lean 4.35.0 with the Mathlib revision in [lake-manifest.json](../lean/lake-manifest.json). The release replay used preinstalled dependencies and a fresh output directory for the local proof. The instructions in the [README](../README.md) obtain those dependencies with Lake.

**Compilation.** [build.log](build.log) is the transcript for the first 171 modules, including the 35 starting modules and the colouring theorem. [Growth.lean](../lean/Growth.lean) was then added for two separate consequences. It imports the compiled endpoint and Mathlib. The final driver builds all 172 modules together in dependency order.

**Axioms.** [axioms.log](axioms.log) records a second check of the declarations in PushMixed, Optimal and Endpoint and the two consequences in Growth, using the freshly built dependencies. All nine reports list propositional extensionality, classical choice and soundness of quotient types. The replay driver checks the names as well as the list. Source scans are a precaution. The axiom reports and the theorem statements are the important checks.

**Arithmetic.** [numerics.log](numerics.log) records a rational recomputation of the last step. The price slack is measured after using upper bounds for both terms of each price. [stress.log](stress.log) records exact examples for the row correction. A negative slack there is a counterexample to the indicated modification.

The axiom reports say what the formal statements depend on. Evaluating whether the statements match the intended mathematics still involves reading them. The shortest entry point is [precisionColours](../lean/Endpoint.lean).
