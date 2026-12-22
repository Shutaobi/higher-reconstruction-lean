import HigherReconstruction.DiagonalBRTVCWBoundedInternal
import HigherReconstruction.DiagonalBRTVCWBoundedExterior
import HigherReconstruction.DiagonalBRTVCWCofaceNaturality

/-! The two actual component commutations used in the mixed square of
the full first Yoneda differential. The two degree paths have equal
endpoint transports. For postcomposition use the genuine R-linear
target differential; for precomposition use the actual source tensor. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedMixedCorners
open BoundedCoh (target target_eq castComponent)
open BoundedTheta (effectiveDegree)
open BoundedSourceTensor (sourceD)
open BoundedInternal (postD preCast)
open BoundedExterior (exteriorCast exteriorIndex)
open CofaceNaturality (coface_post coface_pre)
open GenericTensorDescend (coface)
open GenericRaw (RowAt)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]

abbrev idx (q : ℤ) (p : ℕ) (i : ℤ) := target i (effectiveDegree q p)

private theorem effective_eq (q : ℤ) (p : ℕ) : effectiveDegree q p = q - (p : ℤ) := by
  cases p with
  | zero => exact (sub_zero q).symm
  | succ p => rfl

private theorem idxPost (q : ℤ) (p : ℕ) (i : ℤ) : idx q p i + 1 = idx (q+1) p i := by
  simp only [idx, target_eq, effective_eq]
  omega

private theorem idxPre (q : ℤ) (p : ℕ) (i : ℤ) : idx q p (i+1) = idx (q+1) p i := by
  simp only [idx, target_eq, effective_eq]
  omega

private abbrev Term0 (B : BoundedCoh R) (j : ℤ) := stage k (B.term j) 0

private def move (B : BoundedCoh R) {i j : ℤ} (h : i = j) :
    Term0 k B i →ₗ[k] Term0 k B j :=
  atZero k (castComponent B h)

private theorem move_comp (B : BoundedCoh R) {i j l : ℤ}
    (h : i = j) (h' : j = l) (x : Term0 k B i) :
    move k B h' (move k B h x) = move k B (h.trans h') x := by
  cases h
  cases h'
  rfl

private theorem d_move (B : BoundedCoh R) {i j : ℤ} (h : i = j) (x : Term0 k B i) :
    sourceD k B 0 j (move k B h x) =
      move k B (congrArg (fun z : ℤ => z+1) h) (sourceD k B 0 i x) := by
  cases h
  rfl

private def postOrd (B : BoundedCoh R) (q : ℤ) (p : ℕ) (i : ℤ) :
    (B.term (idx q p i)).M →ₗ[R] (B.term (idx (q+1) p i)).M :=
  (castComponent B (idxPost q p i)).comp (B.cochain.d (idx q p i))

private def preOrd (B : BoundedCoh R) (q : ℤ) (p : ℕ) (i : ℤ) :
    (B.term (idx q p (i+1))).M →ₗ[R] (B.term (idx (q+1) p i)).M :=
  castComponent B (idxPre q p i)

private theorem postOrd_read (B : BoundedCoh R) (q : ℤ) (p : ℕ) (i : ℤ) :
    postD k B q p i = atZero k (M:=B.term (idx q p i)) (N:=B.term (idx (q+1) p i))
      (postOrd B q p i) := rfl

private theorem preOrd_read (B : BoundedCoh R) (q : ℤ) (p : ℕ) (i : ℤ) :
    preCast k B q p i = atZero k (M:=B.term (idx q p (i+1))) (N:=B.term (idx (q+1) p i))
      (preOrd B q p i) := rfl

private theorem target_post_corner (B : BoundedCoh R) (q : ℤ) (p : ℕ) (i : ℤ)
    (x : Term0 k B (idx q p i)) :
    exteriorCast k B (q+1) p i (postD k B q p i x) =
      postD k B (q+1) (p+1) i (exteriorCast k B q p i x) := by
  change move k B (exteriorIndex (q+1) p i)
      (move k B (idxPost q p i) (sourceD k B 0 (idx q p i) x)) =
    move k B (idxPost (q+1) (p+1) i)
      (sourceD k B 0 (idx (q+1) (p+1) i) (move k B (exteriorIndex q p i) x))
  simp only [d_move, move_comp]

private theorem target_pre_corner (B : BoundedCoh R) (q : ℤ) (p : ℕ) (i : ℤ)
    (x : Term0 k B (idx q p (i+1))) :
    exteriorCast k B (q+1) p i (preCast k B q p i x) =
      preCast k B (q+1) (p+1) i (exteriorCast k B q p (i+1) x) := by
  change move k B (exteriorIndex (q+1) p i) (move k B (idxPre q p i) x) =
    move k B (idxPre (q+1) (p+1) i) (move k B (exteriorIndex q p (i+1)) x)
  simp only [move_comp]

/-- The actual exterior face commutes with the target part of the
internal differential after the literal endpoint casts. -/
theorem post_corner (A B : BoundedCoh R) (q : ℤ) (p : ℕ) (i : ℤ)
    (g : RowAt k (A.term i) (B.term (idx q p i)) p 0) :
    (exteriorCast k B (q+1) p i).comp
        (coface k R (A.term i) (N:=B.term (idx (q+1) p i)) p 0 ((postD k B q p i).comp g)) =
      (postD k B (q+1) (p+1) i).comp
        ((exteriorCast k B q p i).comp (coface k R (A.term i) p 0 g)) := by
  rw [postOrd_read, coface_post]
  exact LinearMap.ext fun x =>
    target_post_corner k B q p i (coface k R (A.term i) p 0 g x)

/-- The source corner uses the same tensor of the actual source
differential before and after one exterior letter is introduced. -/
theorem pre_corner (A B : BoundedCoh R) (q : ℤ) (p : ℕ) (i : ℤ)
    (g : RowAt k (A.term (i+1)) (B.term (idx q p (i+1))) p 0) :
    (exteriorCast k B (q+1) p i).comp
        (coface k R (A.term i) (N:=B.term (idx (q+1) p i)) p 0
          ((preCast k B q p i).comp (g.comp (sourceD k A p i)))) =
      (preCast k B (q+1) (p+1) i).comp
        (((exteriorCast k B q p (i+1)).comp (coface k R (A.term (i+1)) p 0 g)).comp
          (sourceD k A (p+1) i)) := by
  rw [preOrd_read, coface_post]
  rw [show sourceD k A p i = atStage k (M:=A.term i) (N:=A.term (i+1)) p (A.cochain.d i) from rfl,
    coface_pre]
  exact LinearMap.ext fun x =>
    target_pre_corner k B q p i (coface k R (A.term (i+1)) p 0 g (sourceD k A (p+1) i x))

#print axioms post_corner
#print axioms pre_corner
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedMixedCorners
end
