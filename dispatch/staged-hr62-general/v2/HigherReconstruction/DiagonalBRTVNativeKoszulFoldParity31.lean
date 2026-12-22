import HigherReconstruction.DiagonalBRTVNativeKoszulFoldMap31

/-! Parity projections on the actual total Fold. The original d+h
exchanges the two real images and strict K-maps preserve them. -/

noncomputable section
open scoped DirectSum
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable (A : KoszulBounded31 F)
set_option maxHeartbeats 950000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

def foldParityPiece31 (p i : ℤ) : A.base.cochain.X i →ₗ[P k I] foldTotalCarrier31 A :=
  if i%2=p%2 then foldTotalIn31 A i else 0

def foldParityProject31 (p : ℤ) : Module.End (P k I) (foldTotalCarrier31 A) :=
  DirectSum.toModule (P k I) ℤ _ (foldParityPiece31 A p)

theorem foldParityProject_on31 (p i : ℤ) (x : A.base.cochain.X i) :
    foldParityProject31 A p (foldTotalIn31 A i x) =
      if i%2=p%2 then foldTotalIn31 A i x else 0 := by
  have h := DirectSum.toModule_lof (R:=P k I) (M:=fun j : ℤ => A.base.cochain.X j)
    (φ:=foldParityPiece31 A p) i x
  change foldParityProject31 A p (foldTotalIn31 A i x) = foldParityPiece31 A p i x at h
  rw [h,foldParityPiece31]
  split <;> rfl

theorem foldParityProject_square31 (p : ℤ) :
    (foldParityProject31 A p).comp (foldParityProject31 A p) = foldParityProject31 A p := by
  apply DirectSum.linearMap_ext (P k I)
  intro i
  apply LinearMap.ext
  intro x
  change foldParityProject31 A p (foldParityProject31 A p (foldTotalIn31 A i x)) =
    foldParityProject31 A p (foldTotalIn31 A i x)
  rw [foldParityProject_on31]
  by_cases h : i%2=p%2
  · rw [if_pos h,foldParityProject_on31,if_pos h]
  · rw [if_neg h,map_zero]

theorem foldParityProject_sum31 :
    foldParityProject31 A 0 + foldParityProject31 A 1 = LinearMap.id := by
  apply DirectSum.linearMap_ext (P k I)
  intro i
  apply LinearMap.ext
  intro x
  change foldParityProject31 A 0 (foldTotalIn31 A i x) +
    foldParityProject31 A 1 (foldTotalIn31 A i x) = foldTotalIn31 A i x
  rw [foldParityProject_on31,foldParityProject_on31]
  by_cases h : i%2=(0:ℤ)%2
  · have ho : i%2≠(1:ℤ)%2 := by omega
    rw [if_pos h,if_neg ho,add_zero]
  · have ho : i%2=(1:ℤ)%2 := by omega
    rw [if_neg h,if_pos ho,zero_add]

theorem foldParityProject_curved31 (p q : ℤ) (h : q%2=(p+1)%2) :
    (foldParityProject31 A q).comp (foldTotalCurved31 A) =
      (foldTotalCurved31 A).comp (foldParityProject31 A p) := by
  apply DirectSum.linearMap_ext (P k I)
  intro i
  apply LinearMap.ext
  intro x
  change foldParityProject31 A q (foldTotalD31 A (foldTotalIn31 A i x) +
      foldTotalH31 A (foldTotalIn31 A i x)) =
    foldTotalCurved31 A (foldParityProject31 A p (foldTotalIn31 A i x))
  rw [map_add,foldTotalD_on31,foldTotalH_on31,foldParityProject_on31,foldParityProject_on31,
    foldParityProject_on31]
  by_cases hi : i%2=p%2
  · have hd : (i+1)%2=q%2 := by omega
    have hh : (target i (-1))%2=q%2 := by rw [target_eq]; omega
    rw [if_pos hd,if_pos hh,if_pos hi]
    change _ = foldTotalD31 A (foldTotalIn31 A i x) + foldTotalH31 A (foldTotalIn31 A i x)
    rw [foldTotalD_on31,foldTotalH_on31]
  · have hd : (i+1)%2≠q%2 := by omega
    have hh : (target i (-1))%2≠q%2 := by rw [target_eq]; omega
    rw [if_neg hd,if_neg hh,if_neg hi,map_zero,zero_add]

variable {A B : KoszulBounded31 F}

theorem foldParityProject_map31 (f : A ⟶ B) (p : ℤ) :
    (foldParityProject31 B p).comp (foldTotalMap31 f) =
      (foldTotalMap31 f).comp (foldParityProject31 A p) := by
  apply DirectSum.linearMap_ext (P k I)
  intro i
  apply LinearMap.ext
  intro x
  change foldParityProject31 B p (foldTotalMap31 f (foldTotalIn31 A i x)) =
    foldTotalMap31 f (foldParityProject31 A p (foldTotalIn31 A i x))
  rw [foldTotalMap_on31,foldParityProject_on31,foldParityProject_on31]
  by_cases hi : i%2=p%2
  · rw [if_pos hi,if_pos hi,foldTotalMap_on31]
  · rw [if_neg hi,if_neg hi,map_zero]

#print axioms foldParityProject_on31
#print axioms foldParityProject_square31
#print axioms foldParityProject_sum31
#print axioms foldParityProject_curved31
#print axioms foldParityProject_map31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
