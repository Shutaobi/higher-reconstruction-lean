import HigherReconstruction.DiagonalEnhancementCharacter

/-! Isolate the exact remaining equation in the frozen target
coordinate lifts. Keller bijectivity determines each candidate
class and its restriction; its entire center action still has to
be identified on the actual target chart. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
open FormalDiagonalHessian DiagonalOrdinary
open PointRecovery PointRecovery.Morita
open GeneratorAction Keller Keller.Restriction
universe u v c d
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {b : I → P k I} {T : Finset I} (C : Chart T b)
variable {D₀ : Type c} [CategoryTheory.Category.{d} D₀] [CategoryTheory.Preadditive D₀]
variable {D : Triangles D₀} {Y : D₀} {A : Ambient k D}
variable (N : Restriction A b Y) (hN : Keller46 N) {Q₀ : C.SpaceOf → Prop}

theorem diagonalScalar_lift_iff_canonical_center21
    (act : A.HH (-1) → (C.context Q₀).dg.Center) (i : I) :
    (∃ β : A.HH (-1), N.restrict (-1) β = Vector.z b i ∧ act β = C.acting i) ↔
      act ((N.equ hN (-1)).symm (Vector.z b i)) = C.acting i := by
  let E := N.equ hN (-1)
  let β := E.symm (Vector.z b i)
  have hβ : N.restrict (-1) β = Vector.z b i := E.apply_symm_apply (Vector.z b i)
  constructor
  · rintro ⟨x,hx,hc⟩
    have e : x = β := E.injective (hx.trans hβ.symm)
    exact (congrArg act e).symm.trans hc
  · intro hc
    exact ⟨β,hβ,hc⟩

#print axioms diagonalScalar_lift_iff_canonical_center21
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
