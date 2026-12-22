import HigherReconstruction.DiagonalBRTVBoundedQuotientSquarePosAll

/-! The exact two-sector square on words of length at most one.
The differential on the length-one summand, followed by inclusion
in the graded word carrier, is the already accepted dOne. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient

open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

abbrev LowWord (q : ℤ) :=
  (block k K A 0 B q : Type (u+1)) × (block k K A 1 B q : Type (u+1))

def lowD (q : ℤ) : LowWord k K (A:=A) (B:=B) q →ₗ[k] LowWord k K (A:=A) (B:=B) (q+1) where
  toFun x := (dZeroBlock k K q x.1 + mergeOne k K q x.2, internalOne k K q x.2)
  map_add' x y := by
    apply Prod.ext
    · change dZeroBlock k K q (x.1+y.1) + mergeOne k K q (x.2+y.2) =
        (dZeroBlock k K q x.1 + mergeOne k K q x.2) +
          (dZeroBlock k K q y.1 + mergeOne k K q y.2)
      rw [map_add, map_add]
      abel
    · exact map_add (internalOne k K q) x.2 y.2
  map_smul' c x := by
    apply Prod.ext
    · change dZeroBlock k K q (c • x.1) + mergeOne k K q (c • x.2) =
        c • (dZeroBlock k K q x.1 + mergeOne k K q x.2)
      rw [map_smul, map_smul, smul_add]
    · exact map_smul (internalOne k K q) c x.2

def lowIn (q : ℤ) (x : LowWord k K (A:=A) (B:=B) q) : Word k K A B q :=
  wordIn k K 0 q x.1 + wordIn k K 1 q x.2

theorem lowD_length_one (q : ℤ) (x : (block k K A 1 B q : Type (u+1))) :
    lowIn k K (q+1) (lowD k K q (0,x)) = dOne k K q x := by
  change wordIn k K 0 (q+1) (dZeroBlock k K q 0 + mergeOne k K q x) +
    wordIn k K 1 (q+1) (internalOne k K q x) = dOne k K q x
  rw [map_zero, zero_add, dOne_apply]

private theorem dZeroBlock_twice (q : ℤ) (x : (block k K A 0 B q : Type (u+1))) :
    dZeroBlock k K (q+1) (dZeroBlock k K q x) = 0 :=
  congrArg ULift.up (delta_square q x.down)

theorem lowD_square (q : ℤ) :
    (lowD k K (A:=A) (B:=B) (q+1)).comp (lowD k K q) = 0 := by
  apply LinearMap.ext
  intro x
  apply Prod.ext
  · change dZeroBlock k K (q+1) (dZeroBlock k K q x.1 + mergeOne k K q x.2) +
      mergeOne k K (q+1) (internalOne k K q x.2) = 0
    rw [map_add, dZeroBlock_twice, zero_add]
    exact congrArg (fun f => f x.2) (squareZeroBlock_zero k K (A:=A) (B:=B) q)
  · change internalOne k K (q+1) (internalOne k K q x.2) = 0
    exact congrArg (fun f => f x.2) (internalOne_square k K (A:=A) (B:=B) q)

#print axioms lowD
#print axioms lowD_length_one
#print axioms lowD_square

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
