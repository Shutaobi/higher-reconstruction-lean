import HigherReconstruction.DiagonalBRTVInternalHullAmbientSameCone21
import HigherReconstruction.DiagonalBRTVAdmitMatrix
import HigherReconstruction.DiagonalBRTVReversible

/-! Reflect the actual internal represented-cone witness through the
full framed inclusion, and then read its ordinary finite matrix
support. The resulting equality is of the original support predicates. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Slice

open PointRecovery Characteristic.Upper DiagonalRight DiagonalTower
open DiagonalCurved DiagonalWeights FormalDiagonalHessian DiagonalEnriched DiagonalDGA

universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] {p : Periodic A}

private theorem ambientHull_of_sameFramedSupport21 (φ : k →+* A) (K : Probe A p)
    {P : Probe A p → Prop} (e : P = Cones.Thick φ K) {X Y : Subtype P}
    (h : (framed φ P).dg.Hull X Y) : (factors p φ).dg.Hull X.val Y.val := by
  have he : Cones.Thick φ K = (factors p φ).dg.Hull K :=
    funext fun _ => propext ⟨to_hull, from_hull⟩
  have hp := e.trans he
  clear e
  subst P
  exact Table.Hull.ambient_of_internal_sameCone21 (all_cones p φ) h

theorem framedThick_eq_of_internalReverseHull21 (φ : k →+* A) (K : Probe A p)
    (V : Subtype (Cones.Thick φ K))
    (h : (framed φ (Cones.Thick φ K)).dg.Hull V ⟨K, .start⟩) :
    Cones.Thick φ K = Cones.Thick φ V.val := by
  have ha : (factors p φ).dg.Hull V.val K :=
    ambientHull_of_sameFramedSupport21 φ K rfl h
  have hK : Cones.Thick φ V.val K := from_hull ha
  funext X
  exact propext ⟨fun hX => Cones.Thick.trans hK hX,
    fun hX => Cones.Thick.trans V.property hX⟩

#print axioms framedThick_eq_of_internalReverseHull21
end HigherReconstruction.PointRecovery.Morita.Slice
end
