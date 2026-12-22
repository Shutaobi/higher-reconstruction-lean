import HigherReconstruction.DiagonalBRTVBoundedQuotientWordD31TwoCompare
import HigherReconstruction.DiagonalBRTVBoundedQuotientSquareTwoTotal
import HigherReconstruction.DiagonalBRTVBoundedQuotientSquareTwoImage
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

theorem wordD31_square_twoIn (q : ℤ) (w : TwoWord k K (A:=A) (B:=B) q) :
    wordD31 k K (q+1) (wordD31 k K q (twoIn k K q w)) = 0 := by
  calc
    _ = wordD31 k K (q+1) (twoIn k K (q+1) (twoD k K q w)) :=
      congrArg (wordD31 k K (A:=A) (B:=B) (q+1)) (wordD31_twoIn k K q w)
    _ = twoIn k K ((q+1)+1) (twoD k K (q+1) (twoD k K q w)) :=
      wordD31_twoIn k K (q+1) (twoD k K q w)
    _ = twoIn k K (A:=A) (B:=B) ((q+1)+1) 0 :=
      congrArg (twoIn k K (A:=A) (B:=B) ((q+1)+1))
        (LinearMap.congr_fun (twoD_square k K (A:=A) (B:=B) q) w)
    _ = 0 := by
      change (wordIn k K (A:=A) (B:=B) 0 ((q+1)+1) 0 +
        wordIn k K (A:=A) (B:=B) 1 ((q+1)+1) 0) +
        wordIn k K (A:=A) (B:=B) 2 ((q+1)+1) 0 = 0
      simp only [map_zero, add_zero]
theorem wordD31_square_supported_two (q : ℤ) (v : Word k K A B q)
    (hv : ∀ n : ℕ, 2 < n → wordLengthProjection k K q n v = 0) :
    wordD31 k K (q+1) (wordD31 k K q v) = 0 := by
  rcases (twoIn_range_iff k K q v).mpr hv with ⟨w, rfl⟩
  exact wordD31_square_twoIn k K q w
#print axioms wordD31_square_twoIn
#print axioms wordD31_square_supported_two
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
