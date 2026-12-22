import HigherReconstruction.DiagonalBRTVBoundedQuotientWordD31
import HigherReconstruction.DiagonalBRTVBoundedQuotientInternalNCompat
import HigherReconstruction.DiagonalBRTVBoundedQuotientMergeNCompat
import HigherReconstruction.DiagonalBRTVBoundedQuotientSquareTwoEntryCore
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}
private theorem wordD31_regroupLow {T : Type*} [AddCommMonoid T] (a b c d e : T) :
    (a+(c+b))+(e+d) = ((a+b)+(c+d))+e := by abel

theorem wordD31_twoIn (q : ℤ) (w : TwoWord k K (A:=A) (B:=B) q) :
    wordD31 k K q (twoIn k K q w) = twoIn k K (q+1) (twoD k K q w) := by
  let x := w.1.1
  let y := w.1.2
  let z := w.2
  let J := fun n => wordIn k K (A:=A) (B:=B) n q
  let P := fun n => wordIn k K (A:=A) (B:=B) n (q+1)
  let D := wordD31 k K (A:=A) (B:=B) q
  let a := dZeroBlock k K (A:=A) (B:=B) q x
  let b := mergeOne k K (A:=A) (B:=B) q y
  let c := internalOne k K (A:=A) (B:=B) q y
  let d := mergeTwo k K (A:=A) (B:=B) q z
  let e := internalTwo k K (A:=A) (B:=B) q z
  have h0 : D (J 0 x) = P 0 a :=
    (wordD31_wordIn_zero k K q x).trans
      (congrArg (P 0) (LinearMap.congr_fun (internalN_zero k K (A:=A) (B:=B) q) x))
  have h1 : D (J 1 y) = P 1 c + P 0 b :=
    (wordD31_wordIn_succ k K q 0 y).trans (congrArg₂ (· + ·)
      (congrArg (P 1) (LinearMap.congr_fun (internalN_one k K (A:=A) (B:=B) q) y))
      (congrArg (P 0) (LinearMap.congr_fun (mergeN_zero k K (A:=A) (B:=B) q) y)))
  have h2 : D (J 2 z) = P 2 e + P 1 d :=
    (wordD31_wordIn_succ k K q 1 z).trans (congrArg₂ (· + ·)
      (congrArg (P 2) (LinearMap.congr_fun (internalN_two k K (A:=A) (B:=B) q) z))
      (congrArg (P 1) (LinearMap.congr_fun (mergeN_one k K (A:=A) (B:=B) q) z)))
  calc
    _ = (D (J 0 x)+D (J 1 y))+D (J 2 z) :=
      (map_add D (J 0 x+J 1 y) (J 2 z)).trans
        (congrArg (fun v => v+D (J 2 z)) (map_add D (J 0 x) (J 1 y)))
    _ = (P 0 a+(P 1 c+P 0 b))+(P 2 e+P 1 d) :=
      congrArg₂ (· + ·) (congrArg₂ (· + ·) h0 h1) h2
    _ = ((P 0 a+P 0 b)+(P 1 c+P 1 d))+P 2 e := wordD31_regroupLow _ _ _ _ _
    _ = (P 0 (a+b)+P 1 (c+d))+P 2 e :=
      congrArg (fun v => v+P 2 e) (congrArg₂ (· + ·) (map_add (P 0) a b).symm (map_add (P 1) c d).symm)
    _ = (P 0 ((a+b)+0)+P 1 (c+d))+P 2 e :=
      congrArg (fun v => (P 0 v+P 1 (c+d))+P 2 e) (add_zero (a+b)).symm
    _ = _ := rfl
#print axioms wordD31_twoIn
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
