import HigherReconstruction.CompletedDiagonalSymbol

/-!
# Exact product of two actual mixed Clifford generators under symbols

The scalar correction is the bilinear form itself, not just its
symmetrization. This computes actual End composition in degree one.
-/

namespace HigherReconstruction.EndDiagonalTwoSymbols

open CompletedDiagonalOperators CompletedDiagonalCliffordMap CompletedDiagonalEquiv CompletedDiagonalSymbol

noncomputable section

variable {R J : Type*} [CommRing R] [Fintype J]

omit [Fintype J] in
theorem symbol_ι (B : LinearMap.BilinForm R (Pair R (J → R))) (x : Pair R (J → R)) :
    KoszulWick.symbol B (CliffordAlgebra.ι B.toQuadraticMap x) = ExteriorAlgebra.ι R x :=
  CliffordAlgebra.changeForm_ι (KoszulWick.form_change B) x

theorem endSymbol_rep (u : R) (H : Module.Dual R (J → R) →ₗ[R] (J → R)) (x : Mixed u H) :
    endSymbol u H (represent u H x) = KoszulWick.symbol (mixedBilin u H) x := by
  change KoszulWick.symbol (mixedBilin u H) ((representEquiv u H).symm
    (representEquiv u H x)) = _
  rw [AlgEquiv.symm_apply_apply]

theorem endSymbol_generator (u : R) (H : Module.Dual R (J → R) →ₗ[R] (J → R))
    (x : Pair R (J → R)) :
    endSymbol u H (generator u H x) = ExteriorAlgebra.ι R x := by
  rw [← represent_ι, endSymbol_rep, symbol_ι]

theorem endSymbol_two_generators (u : R) (H : Module.Dual R (J → R) →ₗ[R] (J → R))
    (x y : Pair R (J → R)) :
    endSymbol u H (generator u H x * generator u H y) =
      ExteriorAlgebra.ι R x * ExteriorAlgebra.ι R y +
        algebraMap R (Ext R (Pair R (J → R))) ((mixedBilin u H) x y) := by
  rw [← represent_ι u H x, ← represent_ι u H y, ← map_mul, endSymbol_rep,
    KoszulWick.symbol_wedge, symbol_ι]
  change ExteriorAlgebra.ι R x * ExteriorAlgebra.ι R y +
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (Pair R (J → R))))
      ((mixedBilin u H) x) (ExteriorAlgebra.ι R y) = _
  rw [CliffordAlgebra.contractLeft_ι]

#print axioms endSymbol_generator
#print axioms endSymbol_two_generators

end

end HigherReconstruction.EndDiagonalTwoSymbols

