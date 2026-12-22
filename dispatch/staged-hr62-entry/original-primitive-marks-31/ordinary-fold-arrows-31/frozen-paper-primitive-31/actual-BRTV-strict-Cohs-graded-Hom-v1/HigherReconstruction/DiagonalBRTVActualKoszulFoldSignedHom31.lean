import HigherReconstruction.DiagonalBRTVActualKoszulFoldHom31
import HigherReconstruction.DiagonalBRTVActualKoszulGradedHom31

/-! All-degree signed compatibility with the original folded curved
operator, not merely the degree-zero strict morphism compatibility.
The h term vanishes for exactly the source signed submodule. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B : KoszulBounded31 F}

theorem foldTotalCohs_h31 {q : ℤ} {f : Homogeneous A.base B.base q}
    (hf : f ∈ actualKoszulCohsHom31 A B q) :
    (foldTotalHom31 f).comp (foldTotalH31 A) =
      degreeSign (P k I) q • (foldTotalH31 B).comp (foldTotalHom31 f) := by
  have h := (actualKoszulCohsHom_mem31 A B q f).mp hf
  have hh : foldTotalHom31 (regrade (show (-1)+q=q+(-1) by omega) (compose f A.action.h)) =
      foldTotalHom31 (degreeSign (P k I) q • compose B.action.h f) :=
    congrArg (fun z : Homogeneous A.base B.base (q+(-1)) => foldTotalHom31 z) h
  rw [foldTotalHom_regrade31,foldTotalHom_comp31,foldTotalHom_smul31,foldTotalHom_comp31,
    foldTotalHom_h31,foldTotalHom_h31] at hh
  exact hh

theorem foldTotalCohs_curved31 {q : ℤ} {f : Homogeneous A.base B.base q}
    (hf : f ∈ actualKoszulCohsHom31 A B q) :
    foldTotalHom31 (delta q f) = (foldTotalCurved31 B).comp (foldTotalHom31 f) -
      degreeSign (P k I) q • (foldTotalHom31 f).comp (foldTotalCurved31 A) := by
  have hss : degreeSign (P k I) q * degreeSign (P k I) q = 1 := by
    by_cases h : q % 2 = 0
    · simp [degreeSign,h]
    · simp [degreeSign,h]
  have hh : degreeSign (P k I) q • (foldTotalHom31 f).comp (foldTotalH31 A) =
      (foldTotalH31 B).comp (foldTotalHom31 f) := by
    rw [foldTotalCohs_h31 hf,smul_smul,hss,one_smul]
  rw [foldTotalHom_delta31,foldTotalCurved31,foldTotalCurved31,LinearMap.add_comp,LinearMap.comp_add,
    smul_add,hh]
  abel

#print axioms foldTotalCohs_h31
#print axioms foldTotalCohs_curved31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
