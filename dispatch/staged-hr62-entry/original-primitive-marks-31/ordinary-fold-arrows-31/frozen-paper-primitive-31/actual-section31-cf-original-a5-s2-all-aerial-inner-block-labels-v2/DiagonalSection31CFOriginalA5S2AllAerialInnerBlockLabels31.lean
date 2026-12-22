import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialJointRetainedCoordinates31
import Batteries.Tactic.OpenPrivate

/-! The internal retained factor B consists of exactly the original
doubled aerial labels and the true consecutive inner ground labels.
Its positive first-upper height gives the original first-aerial
coordinate read, including at zero parent scale. No normalization of
the collapsed raw restriction of the full factor is made. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped BigOperators Classical

open private cf31A5AllAerialInternal_mem31
  from HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialInternalEllipsoid31

variable {b m : ℕ} {G : Codim b m} (F : RealFace G)
variable (ha : 0 < F.aerials.card)
variable (hAll : F.aerials = Finset.univ)

def cf31A5AllAerialInnerBlock31 : CF31ARRTWRetainedSubset31 b m := by
  let B := (Finset.univ : Finset (CFDoubleLabels31 b m)).filter
    (cf31A5AllAerialCollarClusterLabel31 F)
  refine ⟨B,Finset.one_lt_card.mpr ?_⟩
  refine ⟨.inl 0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,trivial⟩,
    .inr (.inl 0),Finset.mem_filter.mpr ⟨Finset.mem_univ _,trivial⟩,?_⟩
  intro e
  cases e

theorem cf31A5AllAerialInnerBlock_mem31 (i : CFDoubleLabels31 b m) :
    i ∈ (cf31A5AllAerialInnerBlock31 F).val ↔ cf31A5AllAerialCollarClusterLabel31 F i := by
  change i ∈ (Finset.univ : Finset (CFDoubleLabels31 b m)).filter
    (cf31A5AllAerialCollarClusterLabel31 F) ↔ _
  exact ⟨fun hi => (Finset.mem_filter.mp hi).2,
    fun hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩

theorem cf31A5AllAerialInnerBlock_inside31 (i : CFDoubleLabels31 b m)
    (hi : i ∈ (cf31A5AllAerialInnerBlock31 F).val) :
    cf31A5AllAerialCollarClusterLabel31 F i :=
  (cf31A5AllAerialInnerBlock_mem31 F i).mp hi

/-- The inverse of the exact existing internal label map. The
original membership subtype is the codomain. -/
def cf31A5AllAerialInnerBlockFromLabel31 :
    CFDoubleLabels31 (F.aerials.card-1) F.grounds.card →
      ↥(cf31A5AllAerialInnerBlock31 F).val
  | .inl i =>
      ⟨.inl ((cfActualRealFaceLabels31 F).ia (Fin.cast (Nat.sub_add_cancel ha) i)).val,
        (cf31A5AllAerialInnerBlock_mem31 F _).mpr trivial⟩
  | .inr (.inl i) =>
      ⟨.inr (.inl ((cfActualRealFaceLabels31 F).ia (Fin.cast (Nat.sub_add_cancel ha) i)).val),
        (cf31A5AllAerialInnerBlock_mem31 F _).mpr trivial⟩
  | .inr (.inr i) =>
      ⟨.inr (.inr ((cfActualRealFaceLabels31 F).ig i).val),
        (cf31A5AllAerialInnerBlock_mem31 F _).mpr ((cfActualRealFaceLabels31 F).ig i).property⟩

private theorem cf31A5AllAerialInnerBlock_airRoundtrip31
    (i : Fin (F.aerials.card-1+1)) :
    let L := (cfActualRealFaceLabels31 F).ia
    let a := L (Fin.cast (Nat.sub_add_cancel ha) i)
    Fin.cast (Nat.sub_add_cancel ha).symm
      (L.symm ⟨a.val,cf31A5AllAerialInternal_mem31 F hAll a.val⟩) = i := by
  intro L a
  have e : (⟨a.val,cf31A5AllAerialInternal_mem31 F hAll a.val⟩ : ↥F.aerials) = a :=
    Subtype.ext rfl
  rw [e]
  change Fin.cast (Nat.sub_add_cancel ha).symm (L.symm (L (Fin.cast (Nat.sub_add_cancel ha) i))) = i
  rw [Equiv.symm_apply_apply]
  exact Fin.ext rfl

theorem cf31A5AllAerialInnerBlock_labelRoundtrip31
    (q : CFDoubleLabels31 (F.aerials.card-1) F.grounds.card) :
    cf31A5AllAerialInternalLabel31 F ha hAll (cf31A5AllAerialInnerBlock31 F)
      (cf31A5AllAerialInnerBlock_inside31 F) (cf31A5AllAerialInnerBlockFromLabel31 F ha q) = q := by
  rcases q with i | (i | i)
  · exact congrArg Sum.inl (cf31A5AllAerialInnerBlock_airRoundtrip31 F ha hAll i)
  · exact congrArg (fun a : Fin (F.aerials.card-1+1) =>
      (Sum.inr (Sum.inl a) : CFDoubleLabels31 (F.aerials.card-1) F.grounds.card))
      (cf31A5AllAerialInnerBlock_airRoundtrip31 F ha hAll i)
  · let L := (cfActualRealFaceLabels31 F).ig
    have e : L.symm ⟨(L i).val,(L i).property⟩ = i := L.symm_apply_apply i
    exact congrArg (fun a : Fin F.grounds.card =>
      (Sum.inr (Sum.inr a) : CFDoubleLabels31 (F.aerials.card-1) F.grounds.card)) e

def cf31A5AllAerialInnerBlockLabelEquiv31 :
    ↥(cf31A5AllAerialInnerBlock31 F).val ≃ CFDoubleLabels31 (F.aerials.card-1) F.grounds.card where
  toFun := cf31A5AllAerialInternalLabel31 F ha hAll (cf31A5AllAerialInnerBlock31 F)
    (cf31A5AllAerialInnerBlock_inside31 F)
  invFun := cf31A5AllAerialInnerBlockFromLabel31 F ha
  right_inv := cf31A5AllAerialInnerBlock_labelRoundtrip31 F ha hAll
  left_inv _ :=
    cf31A5AllAerialInternalLabel_injective31 F ha hAll (cf31A5AllAerialInnerBlock31 F)
      (cf31A5AllAerialInnerBlock_inside31 F)
      (cf31A5AllAerialInnerBlock_labelRoundtrip31 F ha hAll _)

include hAll in
theorem cf31A5AllAerialInnerBlock_firstLabel31 :
    (cf31A5AllAerialInnerBlockFromLabel31 F ha (.inl 0)).val = .inl 0 := by
  let L : Fin F.aerials.card ≃o ↥F.aerials := F.aerials.orderIsoOfFin rfl
  let i₀ : Fin F.aerials.card := ⟨0,ha⟩
  let p₀ : ↥F.aerials := ⟨0,cf31A5AllAerialInternal_mem31 F hAll 0⟩
  have hl : L i₀ ≤ p₀ := by
    have e : i₀ ≤ L.symm p₀ := by
      change (0:ℕ) ≤ (L.symm p₀).val
      exact Nat.zero_le _
    exact (L.monotone e).trans_eq (L.apply_symm_apply p₀)
  have hr : p₀ ≤ L i₀ := by
    change (0 : Fin (b+1)) ≤ (L i₀).val
    exact Fin.zero_le _
  exact congrArg (fun a : ↥F.aerials => (Sum.inl a.val : CFDoubleLabels31 b m))
    (le_antisymm hl hr)

#print axioms cf31A5AllAerialInnerBlockLabelEquiv31
#print axioms cf31A5AllAerialInnerBlock_firstLabel31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
