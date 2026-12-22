import HigherReconstruction.HHCOSInput
import HigherReconstruction.DiagonalDGA

/-! The indexed cochain and product of the literal COS pieces A.W.
Every operation is the same ambient operation with its given grade proof. -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS
open DiagonalTower DiagonalWeights BarCoderivation
universe u
variable {k : Type u} [Field k]

def indexedCochain21 (A : AlgebraDG k) : Cochain.{u,u} k where
  X i := A.W i
  d i := (A.d.comp (A.W i).subtype).codRestrict (A.W (i+1)) (fun a =>
    A.valid.shift a.property)
  dd _ a := Subtype.ext (A.valid.square a.val)

private def indexedPieceMul21 (A : AlgebraDG k) {p q n : ℤ} (e : p+q=n) :
    A.W p →ₗ[k] A.W q →ₗ[k] A.W n where
  toFun a := {
    toFun b := ⟨a.val*b.val,e ▸ A.valid.product a.property b.property⟩
    map_add' b c := Subtype.ext (mul_add a.val b.val c.val)
    map_smul' r b := by
      apply Subtype.ext
      change a.val * (r • b.val) = r • (a.val*b.val)
      exact mul_smul_comm a.val r b.val }
  map_add' a b := by
    apply LinearMap.ext
    intro c
    exact Subtype.ext (add_mul a.val b.val c.val)
  map_smul' r a := by
    apply LinearMap.ext
    intro b
    apply Subtype.ext
    change (r • a.val) * b.val = r • (a.val*b.val)
    exact smul_mul_assoc r a.val b.val

private theorem indexedTwist_val21 (A : AlgebraDG k) (i p : ℤ) (a : A.W i) :
    (twist p a).val = koszulSign k p • a.val := by
  by_cases h : p % 2 = 0
  · rw [twist,if_pos h,koszulSign,if_pos h,one_smul]
  · rw [twist,if_neg h,koszulSign,if_neg h,neg_one_smul]

def indexedAlgebra21 (A : AlgebraDG k) : DiagonalDGA.Algebra.{u,u} k where
  c := indexedCochain21 A
  u := ⟨1,A.valid.unit⟩
  m := indexedPieceMul21 A
  du := by
    apply Subtype.ext
    change A.d (1 : A.T) = 0
    have h := A.valid.leibniz A.valid.unit (1 : A.T)
    have s : koszulSign k 0 = 1 := by simp [koszulSign]
    have e : A.d (1 : A.T) = A.d 1 + A.d 1 := by
      simpa only [s,one_mul,mul_one,one_smul] using h
    exact add_left_cancel (e.symm.trans (add_zero (A.d (1 : A.T))).symm)
  unit a := ⟨Subtype.ext (one_mul a.val),Subtype.ext (mul_one a.val)⟩
  assoc _ _ a b c := Subtype.ext (mul_assoc a.val b.val c.val)
  leibniz {p q n} e a b := by
    apply Subtype.ext
    change A.d (a.val*b.val) =
      A.d a.val*b.val +
        (twist p (indexedPieceMul21 A (show p+(q+1)=n+1 by omega)
          a ((indexedCochain21 A).d q b))).val
    rw [indexedTwist_val21]
    exact A.valid.leibniz a.property b.val

#print axioms indexedCochain21
#print axioms indexedAlgebra21
end HigherReconstruction.HHPrimitive.COS
end
