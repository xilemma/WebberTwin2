Objective
Formalize H. J. Weber's paper, Twin Prime Sieve (arXiv:1203.5240v7), in Lean 4 using Mathlib. The original LaTeX source is provided in adhjwarx.tex.
This is a pedagogical exercise to evaluate AI-assisted mathematical formalization and verification. The objective is to evaluate the paper as written, not to improve, optimize or repair its mathematics.
Requirements
* Preserve the author's mathematical definitions, terminology, theorem statements, hypotheses, conclusions and proof strategies.
* Maintain traceability between the paper's numbered mathematical results and their Lean counterparts.
* Use existing Mathlib definitions, theorems and tactics where consistent with the author's reasoning.
* Do not substitute alternative mathematical arguments for those presented in the paper.
* Do not silently correct errors, introduce additional hypotheses or modify conclusions.
* Independently identify mathematical errors, ambiguities, unsupported assumptions and logical gaps.
* Where appropriate, produce machine-verified counterexamples.
* Distinguish mathematical invalidity from an inability to complete a Lean proof.
* Do not introduce new axioms. Temporarily use sorry for unresolved proof obligations, but explicitly identify all results that depend upon them.
* Compile and verify the formalization incrementally.
* Use #print axioms to audit completed theorems.
* Include executable examples where appropriate.
Deliverables
1. A functional Lean 4 project with Mathlib, compatible with VS Code.
2. Lean source files organized according to the paper's sections.
3. A concise README containing build and execution instructions.
4. A verification report identifying each mathematical result as verified, unresolved, refuted or ambiguous, with supporting explanations.
Resource constraints
Minimize token consumption, unnecessary dependencies, code duplication and architectural complexity. Avoid lengthy explanatory output unless mathematically necessary.
Proceed incrementally, beginning with Sections 1 and 2. Complete and verify these sections before proceeding further. Report any obstacles rather than spending excessive resources attempting to resolve a single proof.
Create the project and begin implementation.


