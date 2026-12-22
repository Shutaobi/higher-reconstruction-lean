import HigherReconstruction.DiagonalBRTVBoundedQuotientSquareTwoEntry
import HigherReconstruction.DiagonalBRTVBoundedQuotientSquareTwoMiddle
import HigherReconstruction.DiagonalBRTVBoundedQuotientInternalTwoSquareAll

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient

universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

theorem twoD_square (q : ℤ) :
    (twoD k K (A:=A) (B:=B) (q+1)).comp (twoD k K q) = 0 := by
  apply LinearMap.ext
  intro w
  let x := w.1
  let z := w.2
  have hlow : lowD k K (q+1) (lowD k K q x) = 0 :=
    LinearMap.congr_fun (lowD_square k K (A:=A) (B:=B) q) x
  have hfeed : lowD k K (q+1) (mergeLow k K q z) +
      mergeLow k K (q+1) (internalTwo k K q z) = 0 := by
    apply Prod.ext
    · change dZeroBlock k K (q+1) 0 + mergeOne k K (q+1) (mergeTwo k K q z) + 0 = 0
      rw [map_zero, zero_add, add_zero]
      exact LinearMap.congr_fun (squareTwoZero_all k K (A:=A) (B:=B) q) z
    · exact LinearMap.congr_fun (squareTwoMiddle_zero k K (A:=A) (B:=B) q) z
  apply Prod.ext
  · change lowD k K (q+1) (lowD k K q x + mergeLow k K q z) +
      mergeLow k K (q+1) (internalTwo k K q z) = 0
    rw [map_add, hlow, zero_add, hfeed]
  · exact LinearMap.congr_fun (internalTwo_square k K (A:=A) (B:=B) q) z

#print axioms twoD_square

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
