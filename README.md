# Weber's Twin Prime Sieve in Lean

An incremental, critical formalization of H. J. Weber's *Twin Prime Sieve*
(arXiv:1203.5240v7), using the supplied, unchanged [LaTeX source](adhjwarx.tex).
The current scope is **Sections 1–2**. See [VERIFICATION.md](VERIFICATION.md)
for result-by-result status, proof gaps and checked counterexamples.

Install Lean through `elan`, then open this folder in VS Code with the recommended
Lean 4 extension. The project pins Lean and Mathlib to `v4.37.0-rc2`;
`lake-manifest.json` pins exact dependency commits.

```sh
lake exe cache get                              # first checkout: Mathlib cache
lake build                                     # sections and axiom audit
lake env lean WebberTwin2/Examples.lean          # executable illustrations
lake env lean WebberTwin2/AxiomAudit.lean        # repeat #print axioms
```

`Section1.lean` contains Definition 1.1 and Example 1. `Section2/` separates
nearest integers, Corollary 2.3, non-rank progressions and their converse.
All mathematical declarations use namespace `Weber`; import `WebberTwin2` to load
the formalization. No additional dependencies beyond the existing Mathlib project
are required.

The formalization distinguishes the literal and contextual readings of
Corollary 2.3 and refutes the closing claim about larger primes. These findings
do not change the author's statements. Sections 3–6 have not been started.

If this execution environment reports a missing `ELAN_HOME`, set it for the
current PowerShell process: `$env:ELAN_HOME = "$env:USERPROFILE/.elan"`.
