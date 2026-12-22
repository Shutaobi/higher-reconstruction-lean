import D5ActualOriginalEndSheafTopSlot
import D5ActualOriginalCechAnchorHPositive

/-! Degreewise additive comparison of the actual original End-sheaf
sections with the old ordered End cochains. Every slot is nonempty;
the augmentation is not encoded by a fake empty affine chart. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K] {B : Type u} [CommRing B]

theorem nativeD5OriginalEndSheafSupport_nonempty {n : ℕ} (s : Intersection 6 n) :
    s.val.Nonempty :=
  Finset.card_pos.mp (by rw [s.property]; exact Nat.succ_pos n)

def nativeD5OriginalEndSheafTopSlotsAddEquiv
    (a : B →+* chartRing (⊤ : (literalSixChartScheme K).Opens))
    (T : (literalSixChartScheme K).Modules)
    (point : ∀ i, NativeActualTPointwiseSplit T (nativeD5OriginalSixOrderedAtlas K i))
    (n : ℕ) :
    NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤ n ≃+
      Slots (NativeActualCechEndSlot (nativeD5OriginalSixOrderedAtlas K) T) n where
  toFun x s := nativeD5OriginalEndSheafTopSlotAddEquiv K a T point s.val
    (nativeD5OriginalEndSheafSupport_nonempty s) (x s)
  invFun y s := (nativeD5OriginalEndSheafTopSlotAddEquiv K a T point s.val
    (nativeD5OriginalEndSheafSupport_nonempty s)).symm (y s)
  left_inv x := funext fun s => (nativeD5OriginalEndSheafTopSlotAddEquiv K a T point s.val
    (nativeD5OriginalEndSheafSupport_nonempty s)).symm_apply_apply (x s)
  right_inv y := funext fun s => (nativeD5OriginalEndSheafTopSlotAddEquiv K a T point s.val
    (nativeD5OriginalEndSheafSupport_nonempty s)).apply_symm_apply (y s)
  map_add' x y := funext fun s => (nativeD5OriginalEndSheafTopSlotAddEquiv K a T point s.val
    (nativeD5OriginalEndSheafSupport_nonempty s)).map_add (x s) (y s)

#print axioms nativeD5OriginalEndSheafSupport_nonempty
#print axioms nativeD5OriginalEndSheafTopSlotsAddEquiv
end HigherReconstruction.D5ActualAffine
end
