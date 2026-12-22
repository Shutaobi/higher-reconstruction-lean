import HigherReconstruction.DiagonalBRTVFoldPointNativeMatrix31
import HigherReconstruction.DiagonalBRTVFoldPointLowTateComplex31
import HigherReconstruction.DiagonalBRTVPointKoszulActualRowComparison31

/-! Descend the actual Fold matrix through the specified P → R and
read it on the single common exterior index. The output parity remains
the literal parity of the original Fold row. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open MvPowerSeries FormalDiagonalHessian CompletedDiagonalOperators CompletedDiagonalSpecialization
open DiagonalOrdinary DiagonalExterior DiagonalWeights DiagonalRect DiagonalMixed ExteriorFiniteBasis
open PointRecovery PointRecovery.Morita DiagonalRight
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (hb : Splits F b)

def pointFoldReducedWholeRead31 (p : ℤ) (x : Fold.Row (point hb) p → R) (j : Leg I) : R :=
  if h : 2*((p+len I j)/2)=p+len I j then x ⟨j,h⟩ else 0

private theorem pointFoldReducedWholeRead31_reduce (p : ℤ) (x : (point hb).obj.part p) (j : Leg I) :
    pointFoldReducedWholeRead31 hb p (foldPartReduce31 s (point hb) p x) j =
      s.π (pointFoldWholeRead31 hb p x j) := by
  by_cases h : 2*((p+len I j)/2)=p+len I j
  · rw [pointFoldReducedWholeRead31, dif_pos h, pointFoldWholeRead31, dif_pos h]
    rfl
  · rw [pointFoldReducedWholeRead31, dif_neg h, pointFoldWholeRead31, dif_neg h, map_zero]

def pointFoldReducedPure31 (z : Leg I → R) (i : Leg I) : R :=
  ∑ j : Leg I, z j * s.π (pointFoldPureCoeff31 b i j)

theorem pointFoldReducedPure31_split (z : Leg I → R) (i : Leg I) :
    pointFoldReducedPure31 (b:=b) s z i =
      pointKoszulReducedMatrix31 s (pointAmbientContract31 k I) z i +
        pointKoszulReducedMatrix31 s (wedge b) z i := by
  simp only [pointFoldReducedPure31, pointKoszulReducedMatrix31, pointFoldPureCoeff31,
    pointAmbientContract31, map_add, mul_add, Finset.sum_add_distrib]

theorem foldReducedDOne31_native_matrix (x : Fold.Row (point hb) (-1) → R)
    (i : Fold.Row (point hb) 0) :
    foldReducedDOne31 s (point hb) x i =
      pointFoldReducedPure31 (b:=b) s (pointFoldReducedWholeRead31 hb (-1) x) i.val := by
  obtain ⟨a,rfl⟩ := foldPartReduce31_onto s (point hb) (-1) x
  unfold foldReducedDOne31
  rw [foldPartReducedMap31_read s (point hb)]
  change s.π (Fold.read (point hb) 0 (Fold.d₁ (point hb) a) i) = _
  rw [foldPointDOne31_native_matrix hb a i, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, pointFoldReducedWholeRead31_reduce s hb]

theorem foldReducedDZero31_native_matrix (x : Fold.Row (point hb) 0 → R)
    (i : Fold.Row (point hb) (-1)) :
    foldReducedDZero31 s (point hb) x i =
      pointFoldReducedPure31 (b:=b) s (pointFoldReducedWholeRead31 hb 0 x) i.val := by
  obtain ⟨a,rfl⟩ := foldPartReduce31_onto s (point hb) 0 x
  unfold foldReducedDZero31
  rw [foldPartReducedMap31_read s (point hb)]
  change s.π (Fold.read (point hb) (-1) (Fold.d₀ (point hb) a) i) = _
  rw [foldPointDZero31_native_matrix hb a i, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, pointFoldReducedWholeRead31_reduce s hb]

def pointParityUniform31 (n : ℤ) (x : PointParityRows31 hb → R) : Leg I → R :=
  if n % 2 = 0 then pointFoldReducedWholeRead31 hb 0 (fun j => x (Sum.inl j))
  else pointFoldReducedWholeRead31 hb (-1) (fun j => x (Sum.inr j))

def pointParityEmbed31 (n : ℤ) (z : Leg I → R) : PointParityRows31 hb → R
  | Sum.inl j => if n%2=0 then z j.val else 0
  | Sum.inr j => if n%2=0 then 0 else z j.val

omit [Algebra k R] in
theorem pointParityUniform31_wrong (n : ℤ) (x : PointParityRows31 hb → R) (j : Leg I)
    (h : len I j%2 ≠ n%2) : pointParityUniform31 hb n x j = 0 := by
  by_cases hn : n%2=0
  · rw [pointParityUniform31, if_pos hn, pointFoldReducedWholeRead31, dif_neg (by omega)]
  · rw [pointParityUniform31, if_neg hn, pointFoldReducedWholeRead31, dif_neg (by omega)]

omit [Algebra k R] in
theorem pointParityUniform31_embed_at (n : ℤ) (z : Leg I → R) (j : Leg I)
    (h : len I j%2 = n%2) :
    pointParityUniform31 hb n (pointParityEmbed31 hb n z) j = z j := by
  by_cases hn : n%2=0
  · rw [pointParityUniform31, if_pos hn, pointFoldReducedWholeRead31, dif_pos (by omega)]
    change (if n%2=0 then z j else 0) = z j
    rw [if_pos hn]
  · rw [pointParityUniform31, if_neg hn, pointFoldReducedWholeRead31, dif_pos (by omega)]
    change (if n%2=0 then 0 else z j) = z j
    rw [if_neg hn]

omit [Algebra k R] in
theorem pointParityEmbed31_uniform (n : ℤ) (x : PointParityRows31 hb → R) (hx : pointFullFoldRow31 hb n x) :
    pointParityEmbed31 hb n (pointParityUniform31 hb n x) = x := by
  funext i
  cases i with
  | inl i =>
    by_cases hn : n%2=0
    · change (if n%2=0 then pointParityUniform31 hb n x i.val else 0)=_
      have he : 2*((0+len I i.val)/2)=0+len I i.val := i.property
      rw [if_pos hn, pointParityUniform31, if_pos hn,
        pointFoldReducedWholeRead31, dif_pos he]
    · change (if n%2=0 then pointParityUniform31 hb n x i.val else 0)=_
      rw [if_neg hn, hx (Sum.inl i) (fun h => hn h.2)]
  | inr i =>
    by_cases hn : n%2=0
    · change (if n%2=0 then 0 else pointParityUniform31 hb n x i.val)=_
      rw [if_pos hn, hx (Sum.inr i) (fun h => h.2 hn)]
    · change (if n%2=0 then 0 else pointParityUniform31 hb n x i.val)=_
      have he : 2*((-1+len I i.val)/2)=-1+len I i.val := i.property
      rw [if_neg hn, pointParityUniform31, if_neg hn,
        pointFoldReducedWholeRead31, dif_pos he]

theorem pointParityUniform31_d_at (n : ℤ) (x : PointParityRows31 hb → R) (i : Leg I)
    (hi : len I i%2=(n+1)%2) :
    pointParityUniform31 hb (n+1) (pointParityD31 s hb x) i =
      pointFoldReducedPure31 (b:=b) s (pointParityUniform31 hb n x) i := by
  by_cases hn : (n+1)%2=0
  · have hp : n%2≠0 := by omega
    have hj : 2*((0+len I i)/2)=0+len I i := by omega
    have he : pointParityUniform31 hb n x =
        pointFoldReducedWholeRead31 hb (-1) (fun j => x (Sum.inr j)) := by
      rw [pointParityUniform31, if_neg hp]
    rw [he, pointParityUniform31, if_pos hn, pointFoldReducedWholeRead31, dif_pos hj]
    exact foldReducedDOne31_native_matrix s hb (fun j => x (Sum.inr j)) ⟨i,hj⟩
  · have hp : n%2=0 := by omega
    have hj : 2*((-1+len I i)/2)=-1+len I i := by omega
    have he : pointParityUniform31 hb n x =
        pointFoldReducedWholeRead31 hb 0 (fun j => x (Sum.inl j)) := by
      rw [pointParityUniform31, if_pos hp]
    rw [he, pointParityUniform31, if_neg hn, pointFoldReducedWholeRead31, dif_pos hj]
    exact foldReducedDZero31_native_matrix s hb (fun j => x (Sum.inl j)) ⟨i,hj⟩

#print axioms pointFoldReducedPure31_split
#print axioms foldReducedDOne31_native_matrix
#print axioms foldReducedDZero31_native_matrix
#print axioms pointParityUniform31_wrong
#print axioms pointParityUniform31_embed_at
#print axioms pointParityEmbed31_uniform
#print axioms pointParityUniform31_d_at
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
