import HigherReconstruction.DiagonalBRTVCanonicalComplexOriginalProfile31
import HigherReconstruction.PeifferKnorrerStable

/-! The complex paper's implication (ii) → (iii) on the two original
equations. The two numbers of appended hyperbolic pairs are exactly
the minimal ones dictated by the same Morse profile. The root input is
the ordinary polynomial-root property of the coefficient field. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart.Equation
open Characteristic.K.HExt.Polar
open BRTV.Hyperbolic

variable {I I' R R' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  [CommRing R] [CommRing R'] [_root_.Algebra ℂ R] [_root_.Algebra ℂ R']
  (E : Equation ℂ I R) (F : Equation ℂ I' R') (M : Morse ℂ)

theorem originalMinimalContact_complex_of_profile31
    (roots : HHPrimitive.Block.RootCondition ℂ) (p : E.OriginalProfile F M) :
    E.MinimalContact F M :=
  E.exact_minimal F M roots p

theorem originalMinimalPaddedRing_complex_of_profile31
    (roots : HHPrimitive.Block.RootCondition ℂ) (p : E.OriginalProfile F M) :
    (0 < E.padLeft F M ↔ Fintype.card I < Fintype.card I') ∧
      (0 < E.padRight F M ↔ Fintype.card I' < Fintype.card I) ∧
      (E.padLeft F M = 0 ∨ E.padRight F M = 0) ∧
      Nonempty (rings E.F (E.padLeft F M) ≃ₐ[ℂ] rings F.F (E.padRight F M)) := by
  have m := E.originalMinimalContact_complex_of_profile31 F M roots p
  have o := ((E.split M).parity_iff (F.split M)).mp p.2
  have s := E.original_stable F M roots o p.1
  exact ⟨m.1, m.2.1, s.1, s.2⟩

#print axioms originalMinimalContact_complex_of_profile31
#print axioms originalMinimalPaddedRing_complex_of_profile31
end HigherReconstruction.ResidueDual.Node.Chart.Equation
end
