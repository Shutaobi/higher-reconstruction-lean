# Verification, 2026-12-22 (original Peiffer kernel equivalence)

- Sec051PeifferKernelEquiv.lean source SHA-256 90fece7f6f9fd65fc092c0a234e73a604338ae59b6b067bfc08994e7a936bcb1; object SHA-256 a7810748b99a393614f19307c4a8e9e14392e5fffbb413882a8dca65e734eb11.
- Lean 4.24.0, pinned baseline objects plus its three explicitly verified PaperJoins imports, lean -j1 -DwarningAsError=true -o, exit 0 in 40.43 seconds. Both queried declarations use only standard axioms.
- The actual maps on the original boundary kernel and tensor-evaluation kernel are inverse k-linear maps. This is not yet the full geometric coefficient or a bimodule/stable-Hom identification.
