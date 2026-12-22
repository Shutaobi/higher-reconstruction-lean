import HigherReconstruction.DiagonalBRTVCWOmegaBoundedCupConvolution31
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Reindex the actual two Fin convolution bracketings of three
nonnegative arities. The labels do not change: i,j,k are still the
original ordered cut. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open scoped BigOperators

private def cupTripleSplit31 (n : ℕ) (x : Σ j : Fin (n+1), Fin (j.val+1)) :
    Σ i : Fin (n+1), Fin ((n-i.val)+1) := by
  have hj := x.1.isLt
  have hi := x.2.isLt
  let i : Fin (n+1) := ⟨x.2.val, by omega⟩
  exact ⟨i, ⟨x.1.val-x.2.val, by change x.1.val-x.2.val < (n-x.2.val)+1; omega⟩⟩

private def cupTripleUnsplit31 (n : ℕ) (x : Σ i : Fin (n+1), Fin ((n-i.val)+1)) :
    Σ j : Fin (n+1), Fin (j.val+1) := by
  have hi := x.1.isLt
  have hj := x.2.isLt
  let j : Fin (n+1) := ⟨x.1.val+x.2.val, by omega⟩
  exact ⟨j, ⟨x.1.val, by change x.1.val < (x.1.val+x.2.val)+1; omega⟩⟩

private theorem cupFin_heq_of_val31 {m n : ℕ} (hn : m=n) (x : Fin m) (y : Fin n)
    (h : x.val=y.val) : HEq x y := by
  cases hn
  exact heq_of_eq (Fin.ext h)

def cupTripleCutsEquiv31 (n : ℕ) :
    (Σ j : Fin (n+1), Fin (j.val+1)) ≃ (Σ i : Fin (n+1), Fin ((n-i.val)+1)) where
  toFun := cupTripleSplit31 n
  invFun := cupTripleUnsplit31 n
  left_inv := by
    rintro ⟨j,i⟩
    have hi := i.isLt
    let x := cupTripleUnsplit31 n (cupTripleSplit31 n ⟨j,i⟩)
    have h : x.1 = j := by
      apply Fin.ext
      change i.val+(j.val-i.val)=j.val
      omega
    apply Sigma.ext h
    exact cupFin_heq_of_val31 (congrArg (fun w : Fin (n+1) => w.val+1) h) x.2 i rfl
  right_inv := by
    rintro ⟨i,j⟩
    let x := cupTripleSplit31 n (cupTripleUnsplit31 n ⟨i,j⟩)
    have h : x.1 = i := Fin.ext rfl
    apply Sigma.ext h
    apply cupFin_heq_of_val31 (congrArg (fun w : Fin (n+1) => (n-w.val)+1) h) x.2 j
    change (i.val+j.val)-i.val=j.val
    omega

theorem cupTriple_sum_reindex31 {V : Type*} [AddCommMonoid V] (n : ℕ) (f : ℕ → ℕ → ℕ → V) :
    (∑ j : Fin (n+1), ∑ i : Fin (j.val+1), f i.val (j.val-i.val) (n-j.val)) =
    (∑ i : Fin (n+1), ∑ j : Fin ((n-i.val)+1), f i.val j.val ((n-i.val)-j.val)) := by
  let F (x : Σ j : Fin (n+1), Fin (j.val+1)) := f x.2.val (x.1.val-x.2.val) (n-x.1.val)
  let G (x : Σ i : Fin (n+1), Fin ((n-i.val)+1)) := f x.1.val x.2.val ((n-x.1.val)-x.2.val)
  calc
    _ = ∑ x, F x := (Fintype.sum_sigma F).symm
    _ = ∑ x, G x := by
      refine Fintype.sum_equiv (cupTripleCutsEquiv31 n) F G ?_
      rintro ⟨j,i⟩
      change f i.val (j.val-i.val) (n-j.val) =
        f i.val (j.val-i.val) ((n-i.val)-(j.val-i.val))
      have hj := j.isLt
      have hi := i.isLt
      have h : n-j.val = (n-i.val)-(j.val-i.val) := by omega
      rw [h]
    _ = _ := Fintype.sum_sigma G

#print axioms cupTripleCutsEquiv31
#print axioms cupTriple_sum_reindex31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
