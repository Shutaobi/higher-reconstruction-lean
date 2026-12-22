import HigherReconstruction.PeifferNodeSquares
import HigherReconstruction.PeifferNodeSplit

/-! # Fixed series have exactly the two parities 00 and 11 -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
open PowerSeries
universe u
variable {k : Type u} [Field k]

def evenRows (x : Triple k) : Triple k := mk fun i => mk fun j => coeff (2*j) (coeff (2*i) x)
def oddRows (x : Triple k) : Triple k := mk fun i => mk fun j => coeff (2*j+1) (coeff (2*i+1) x)

theorem even_expand (x y : Triple k) : evenRows (parityPair x y) = x := by
  ext i j : 2
  rw [evenRows,coeff_mk,coeff_mk,expand_even,double_even]

theorem odd_expand (x y : Triple k) : oddRows (parityPair x y) = y := by
  ext i j : 2
  rw [oddRows,coeff_mk,coeff_mk,expand_odd,coeff_succ_X_mul,double_even]

variable [NeZero (2:k)]

theorem missing01 (x : Triple k) (h : negBoth k x = x) (i j : ℕ) :
    coeff (2*j+1) (coeff (2*i) x) = 0 := by
  have e := congrArg (fun z => coeff (2*j+1) (coeff (2*i) z)) h
  dsimp only at e
  rw [neg_coeff,pow_mul,neg_one_sq,one_pow,one_mul,coeff_rescale,pow_succ,pow_mul,
    neg_one_sq,one_pow,one_mul,neg_one_mul] at e
  exact cancel_two k _ ((congrArg (· + coeff (2*j+1) (coeff (2*i) x)) e.symm).trans (neg_add_cancel _))

theorem missing10 (x : Triple k) (h : negBoth k x = x) (i j : ℕ) :
    coeff (2*j) (coeff (2*i+1) x) = 0 := by
  have e := congrArg (fun z => coeff (2*j) (coeff (2*i+1) z)) h
  dsimp only at e
  rw [neg_coeff,pow_succ,pow_mul,neg_one_sq,one_pow,one_mul,neg_one_mul,map_neg,
    coeff_rescale,pow_mul,neg_one_sq,one_pow,one_mul] at e
  exact cancel_two k _ ((congrArg (· + coeff (2*j) (coeff (2*i+1) x)) e.symm).trans (neg_add_cancel _))

theorem recover (x : Triple k) (h : negBoth k x = x) : parityPair (evenRows x) (oddRows x) = x := by
  ext i j : 2
  rcases parity i with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · rw [expand_even]
    rcases parity j with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · rw [double_even,evenRows,coeff_mk,coeff_mk]
    · rw [double_odd,missing01 _ h]
  · rw [expand_odd]
    rcases parity j with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · rw [missing10 _ h]
      cases j with
      | zero => rw [Nat.mul_zero,coeff_zero_X_mul]
      | succ j => rw [show 2*(j+1)=2*j+1+1 by omega,coeff_succ_X_mul,double_odd]
    · rw [coeff_succ_X_mul,double_even,oddRows,coeff_mk,coeff_mk]

abbrev Fixed (k : Type u) [Field k] := (reflection k).base

def toFixed (k : Type u) [Field k] [NeZero (2:k)] : (Triple k × Triple k) ≃ Fixed k where
  toFun p := ⟨parityPair p.1 p.2,expand_fixed p.1 p.2⟩
  invFun x := (evenRows x.val, oddRows x.val)
  left_inv _ := Prod.ext (even_expand _ _) (odd_expand _ _)
  right_inv x := Subtype.ext (recover _ x.property)

#print axioms toFixed
end HigherReconstruction.ResidueDual.Node
