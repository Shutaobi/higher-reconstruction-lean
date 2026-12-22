import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialFullNormalRecover31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialInnerBlockLabels31
import Batteries.Tactic.OpenPrivate

/-! Exact inward affine reconstruction on the actual first-aerial
inner chart and original all-aerial S₂ collar. For an arbitrary
original ordered open configuration use its same first upper
point and unique actual outside ground. The proof does not use an
inverse-continuity lemma, a range condition, or a corner atlas. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical

open private cf31A5JointAirIndex31 cf31A5JointGroundIndex31
  from HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialAmbientRawDoubled31
open private cf31A5AllAerialInternal_mem31
  from HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialInternalEllipsoid31

variable {b m : ℕ} {G : Codim b m} (F : RealFace G)
variable (ha : 0 < F.aerials.card)
variable (hAll : F.aerials = Finset.univ)

abbrev cf31A5AllAerialInwardAirLabel31 (i : Fin (F.aerials.card-1+1)) : Fin (b+1) :=
  ((cfActualRealFaceLabels31 F).ia (Fin.cast (Nat.sub_add_cancel ha) i)).val

abbrev cf31A5AllAerialInwardGroundLabel31 (i : Fin F.grounds.card) : Fin m :=
  ((cfActualRealFaceLabels31 F).ig i).val

include hAll in
theorem cf31A5AllAerialInwardAirLabel_zero31 :
    cf31A5AllAerialInwardAirLabel31 F ha 0 = 0 :=
  Sum.inl.inj (cf31A5AllAerialInnerBlock_firstLabel31 F ha hAll)

def cf31A5AllAerialInwardInnerConfig31 (U : CFConfPlus31 ℝ b m) :
    CFConfPlus31 ℝ (F.aerials.card-1) F.grounds.card where
  air i := U.air (cf31A5AllAerialInwardAirLabel31 F ha i)
  real i := U.real (cf31A5AllAerialInwardGroundLabel31 F i)
  positive i := U.positive (cf31A5AllAerialInwardAirLabel31 F ha i)
  distinct := by
    intro i j e
    have hit := Subtype.ext (U.distinct e)
    have eq := (cfActualRealFaceLabels31 F).ia.injective hit
    exact Fin.ext (congrArg (fun q : Fin F.aerials.card => q.val) eq)
  ordered := by
    intro i j e
    exact U.ordered ((cfActualRealFaceLabels31 F).inner_order e)

def cf31A5AllAerialInwardInnerChart31 (U : CFConfPlus31 ℝ b m) :
    OpenChart ℝ (F.aerials.card-1) F.grounds.card :=
  cfNormalizeAffine31 (cf31A5AllAerialInwardInnerConfig31 F ha U)

private theorem cf31A5AllAerialInwardAirLabel_cancel31 (i : Fin (b+1)) :
    cf31A5AllAerialInwardAirLabel31 F ha (cf31A5JointAirIndex31 F ha hAll i) = i := by
  let A := (cfActualRealFaceLabels31 F).ia
  let p : ↥F.aerials := ⟨i,cf31A5AllAerialInternal_mem31 F hAll i⟩
  have c : Fin.cast (Nat.sub_add_cancel ha) (cf31A5JointAirIndex31 F ha hAll i) = A.symm p :=
    Fin.ext rfl
  change (A (Fin.cast (Nat.sub_add_cancel ha) (cf31A5JointAirIndex31 F ha hAll i))).val = p.val
  rw [c,Equiv.apply_symm_apply]

private theorem cf31A5AllAerialInwardGroundLabel_cancel31 (i : Fin m) (hi : i ∈ F.grounds) :
    cf31A5AllAerialInwardGroundLabel31 F (cf31A5JointGroundIndex31 F i hi) = i :=
  congrArg Subtype.val ((cfActualRealFaceLabels31 F).ig.apply_symm_apply ⟨i,hi⟩)

include hAll in
theorem cf31A5AllAerialInwardInnerChart_aerial31 (U : CFConfPlus31 ℝ b m) (i : Fin (b+1)) :
    aerial (cf31A5AllAerialInwardInnerChart31 F ha U).val (cf31A5JointAirIndex31 F ha hAll i) =
      cfAffinePointNormalize31 (U.air 0).1 (U.air 0).2 (U.air i) := by
  let V := cf31A5AllAerialInwardInnerConfig31 F ha U
  change aerial (cfNormalizeAffineRaw31 V) (cf31A5JointAirIndex31 F ha hAll i) = _
  rw [cfNormalizeAffineAerial31]
  change cfAffinePointNormalize31
    (U.air (cf31A5AllAerialInwardAirLabel31 F ha 0)).1
    (U.air (cf31A5AllAerialInwardAirLabel31 F ha 0)).2
    (U.air (cf31A5AllAerialInwardAirLabel31 F ha (cf31A5JointAirIndex31 F ha hAll i))) = _
  rw [cf31A5AllAerialInwardAirLabel_zero31 F ha hAll,cf31A5AllAerialInwardAirLabel_cancel31 F ha hAll i]

include hAll in
theorem cf31A5AllAerialInwardInnerChart_ground31
    (U : CFConfPlus31 ℝ b m) (i : Fin m) (hi : i ∈ F.grounds) :
    (cf31A5AllAerialInwardInnerChart31 F ha U).val (.inr (cf31A5JointGroundIndex31 F i hi)) =
      (U.real i-(U.air 0).1)/(U.air 0).2 := by
  change (U.real (cf31A5AllAerialInwardGroundLabel31 F (cf31A5JointGroundIndex31 F i hi)) -
    (U.air (cf31A5AllAerialInwardAirLabel31 F ha 0)).1) /
    (U.air (cf31A5AllAerialInwardAirLabel31 F ha 0)).2 = _
  rw [cf31A5AllAerialInwardAirLabel_zero31 F ha hAll,cf31A5AllAerialInwardGroundLabel_cancel31 F i hi]

#print axioms cf31A5AllAerialInwardAirLabel_zero31
#print axioms cf31A5AllAerialInwardInnerChart_aerial31
#print axioms cf31A5AllAerialInwardInnerChart_ground31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
