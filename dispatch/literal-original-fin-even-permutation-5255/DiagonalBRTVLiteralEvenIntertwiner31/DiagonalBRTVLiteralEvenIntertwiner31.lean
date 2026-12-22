import HigherReconstruction.DiagonalBRTVEntryFormula

/-! A literal even matrix that strictly intertwines the two given
differentials is a closed arrow in the same original literal table.
The converse needed here is not taken on faith: the actual matrix
entry differential reduces to the commutator at degree zero. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalWeights
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] {f : A} (φ : k →+* A)
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 155000
private abbrev literalSkeletonLocalTable31 (φ : k →+* A) (f : A) := (Z2.literal φ f).dg
local notation "ℒ" => literalSkeletonLocalTable31 φ f

def literalClosedOfEvenIntertwiner31 {q r : Z2.Label f}
    (p : Matrix r.down.size.idx q.down.size.idx A)
    (hg : p ∈ q.down.size.entries r.down.size A 0)
    (hd : r.down.D * p = p * q.down.D) :
    (ℒ).ZMap q r 0 := by
  let x : ((ℒ).hom q r).X 0 := ⟨p,hg⟩
  refine ⟨x,?_⟩
  apply Subtype.ext
  change Z2.raw φ (((ℒ).hom q r).d 0 x) = 0
  rw [Z2.entry_d]
  change r.down.D * p - twist (0:ℤ) (p * q.down.D) = 0
  have ht : twist (0:ℤ) (p * q.down.D) = p * q.down.D := by simp [DiagonalWeights.twist]
  exact (congrArg (fun z => r.down.D * p - z) ht).trans (sub_eq_zero.mpr hd)

theorem literalClosedOfEvenIntertwiner_read31 {q r : Z2.Label f}
    (p : Matrix r.down.size.idx q.down.size.idx A)
    (hg : p ∈ q.down.size.entries r.down.size A 0) (hd : r.down.D * p = p * q.down.D) :
    Z2.raw φ (literalClosedOfEvenIntertwiner31 φ p hg hd).val = p :=
  rfl

#print axioms literalClosedOfEvenIntertwiner31
#print axioms literalClosedOfEvenIntertwiner_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
