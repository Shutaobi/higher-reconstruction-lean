import HigherReconstruction.DiagonalBRTVFoldPointReducedNativeMatrix31
import HigherReconstruction.DiagonalBRTVPointReducedExteriorOps31

/-! Read a low Tate differential in a surviving actual exterior slot.
The same parity read is injective on the genuine low Fold row, and
low-support exterior vectors give actual low Tate primitives. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian DiagonalOrdinary DiagonalExterior DiagonalWeights DiagonalMixed
open PointRecovery PointRecovery.Morita DiagonalRight
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (hb : Splits F b)

omit [Algebra k R] in
theorem pointParityUniform31_zero (n : ℤ) :
    pointParityUniform31 hb n (0 : PointParityRows31 hb → R) = 0 := by
  funext i
  unfold pointParityUniform31
  split <;> unfold pointFoldReducedWholeRead31 <;> split <;> rfl

omit [Algebra k R] in
theorem pointParityUniform31_sub (n : ℤ) (x y : PointParityRows31 hb → R) :
    pointParityUniform31 hb n (x-y) = pointParityUniform31 hb n x - pointParityUniform31 hb n y := by
  funext i
  by_cases hn : n%2=0
  · simp only [pointParityUniform31, if_pos hn, pointFoldReducedWholeRead31, Pi.sub_apply]
    split <;> simp
  · simp only [pointParityUniform31, if_neg hn, pointFoldReducedWholeRead31, Pi.sub_apply]
    split <;> simp

omit [Algebra k R] in
theorem pointParityUniform31_embed (n : ℤ) (z : Leg I → R)
    (hz : ∀ i, len I i%2 ≠ n%2 → z i=0) :
    pointParityUniform31 hb n (pointParityEmbed31 hb n z) = z := by
  funext i
  by_cases hi : len I i%2=n%2
  · exact pointParityUniform31_embed_at hb n z i hi
  · rw [pointParityUniform31_wrong hb n _ i hi, hz i hi]

omit [Algebra k R] in
theorem pointParityUniform31_injective_low (n : ℤ) (x y : pointLowTateTerm31 (R:=R) hb n)
    (h : pointParityUniform31 hb n x.val = pointParityUniform31 hb n y.val) : x = y := by
  apply Subtype.ext
  have h' := congrArg (pointParityEmbed31 hb n) h
  rw [pointParityEmbed31_uniform hb n x.val (pointLowTate_full_of_mem31 hb n x.val x.property),
    pointParityEmbed31_uniform hb n y.val (pointLowTate_full_of_mem31 hb n y.val y.property)] at h'
  exact h'

omit [Algebra k R] in
theorem pointParityEmbed31_mem_low (n : ℤ) (hn : n≤0) (z : Leg I → R)
    (hz : ∀ i : Leg I, -n < len I i → z i=0) :
    pointParityEmbed31 hb n z ∈ pointLowTateTerm31 (R:=R) hb n := by
  intro i hi
  cases i with
  | inl i =>
    change (if n%2=0 then z i.val else 0)=0
    by_cases hp : n%2=0
    · rw [if_pos hp]
      exact hz i.val (lt_of_not_ge (fun h => hi ⟨hn,hp,h⟩))
    · rw [if_neg hp]
  | inr i =>
    change (if n%2=0 then 0 else z i.val)=0
    by_cases hp : n%2=0
    · rw [if_pos hp]
    · rw [if_neg hp]
      exact hz i.val (lt_of_not_ge (fun h => hi ⟨hn,hp,h⟩))

omit [Algebra k R] in
theorem pointParityUniform31_low_zero (n : ℤ) (x : pointLowTateTerm31 (R:=R) hb n) (i : Leg I)
    (hi : -n < len I i) : pointParityUniform31 hb n x.val i = 0 := by
  by_cases hn : n%2=0
  · rw [pointParityUniform31, if_pos hn, pointFoldReducedWholeRead31]
    split
    · exact x.property _ (fun hf => (not_le_of_gt hi) hf.2.2)
    · rfl
  · rw [pointParityUniform31, if_neg hn, pointFoldReducedWholeRead31]
    split
    · exact x.property _ (fun hf => (not_le_of_gt hi) hf.2.2)
    · rfl

omit [Algebra k R] in
theorem pointParityUniform31_cut_at (n : ℤ) (hn : n≤0) (x : PointParityRows31 hb → R)
    (i : Leg I) (hi : len I i%2=n%2) (hl : len I i≤-n) :
    pointParityUniform31 hb n (pointLowTateCut31 hb n x) i = pointParityUniform31 hb n x i := by
  classical
  by_cases h : n%2=0
  · have jh : 2*((0+len I i)/2)=0+len I i := by omega
    let j : Fold.Row (point hb) 0 := ⟨i,jh⟩
    have hj : pointLowTateMask31 hb n (Sum.inl j) := ⟨hn,h,hl⟩
    have ht := pointLowTateCut31_coord hb n x (Sum.inl j)
    rw [if_pos hj] at ht
    simpa only [pointParityUniform31, if_pos h, pointFoldReducedWholeRead31, dif_pos jh] using ht
  · have jh : 2*((-1+len I i)/2)=-1+len I i := by omega
    let j : Fold.Row (point hb) (-1) := ⟨i,jh⟩
    have hj : pointLowTateMask31 hb n (Sum.inr j) := ⟨hn,h,hl⟩
    have ht := pointLowTateCut31_coord hb n x (Sum.inr j)
    rw [if_pos hj] at ht
    simpa only [pointParityUniform31, if_neg h, pointFoldReducedWholeRead31, dif_pos jh] using ht

theorem pointTateUniformD31_at (n : ℤ) (hn : n+1≤0) (x : PointParityRows31 hb → R)
    (i : Leg I) (hp : len I i%2=(n+1)%2) (hl : len I i≤-(n+1)) :
    pointParityUniform31 hb (n+1) (pointLowTateCut31 hb (n+1) (pointParityD31 s hb x)) i =
      pointExteriorC31 s (pointParityUniform31 hb n x) i +
        pointExteriorA31 s b (pointParityUniform31 hb n x) i := by
  rw [pointParityUniform31_cut_at hb (n+1) hn _ i hp hl,
    pointParityUniform31_d_at s hb n x i hp, pointFoldReducedPure31_split]

#print axioms pointParityUniform31_sub
#print axioms pointParityUniform31_embed
#print axioms pointParityUniform31_injective_low
#print axioms pointParityEmbed31_mem_low
#print axioms pointParityUniform31_low_zero
#print axioms pointParityUniform31_cut_at
#print axioms pointTateUniformD31_at
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
