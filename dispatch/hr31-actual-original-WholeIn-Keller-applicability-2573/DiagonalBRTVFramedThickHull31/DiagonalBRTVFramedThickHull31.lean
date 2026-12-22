import HigherReconstruction.DiagonalBRTVFreeHull
import HigherReconstruction.DiagonalBRTVResidueSupportedDense31

/-! The frame on the original factorization closure has exactly the
same homogeneous Hom complexes as the literal representable hull. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Slice
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] {p : Periodic A}
variable (φ : k →+* A) (K : Probe A p)

private theorem framed_generated_by_literal_hull31 (P : Probe A p → Prop)
    (eq : P = (factors p φ).dg.Hull K) (hK : P K)
    (X : (framed φ P).Obj) :
    (framed φ P).dg.Hull (⟨K,hK⟩ : (framed φ P).Obj) X := by
  subst P
  change ((factors p φ).hull K).dg.Hull (⟨K,Table.Hull.base⟩ : ((factors p φ).hull K).Obj) X
  exact Category.hull_generated_inside31 (factors p φ) K X

theorem framed_thick_generated_inside31 (X : (framed φ (Cones.Thick φ K)).Obj) :
    (framed φ (Cones.Thick φ K)).dg.Hull
      (⟨K,Cones.Thick.start⟩ : (framed φ (Cones.Thick φ K)).Obj) X := by
  have eq : Cones.Thick φ K = (factors p φ).dg.Hull K :=
    funext fun _ => propext ⟨Slice.to_hull,Slice.from_hull⟩
  exact framed_generated_by_literal_hull31 φ K _ eq Cones.Thick.start X

#print axioms framed_thick_generated_inside31
end HigherReconstruction.PointRecovery.Morita.Slice
