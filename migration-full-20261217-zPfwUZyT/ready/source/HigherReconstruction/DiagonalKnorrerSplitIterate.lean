import HigherReconstruction.DiagonalKnorrerSplitPlus
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar
open MvPowerSeries FormalDiagonalHessian Axis.Residual Axis.Residual.Small
open BRTV.Hyperbolic
namespace Split
universe u v w
variable {k : Type u} [Field k] {I : Type u} {J : Type w} [Fintype I] [DecidableEq I]
    [Fintype J] (A : Split k I J)
set_option maxHeartbeats 1000000
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 145000

def Pairs (J : Type w) : ℕ → Type w
  | 0 => J
  | n+1 => Option (Pairs J n)

def pairsFin (J : Type w) [Fintype J] : ∀ n, Fintype (Pairs J n)
  | 0 => inferInstanceAs (Fintype J)
  | n+1 =>
    letI := pairsFin J n
    inferInstanceAs (Fintype (Option (Pairs J n)))

attribute [instance] pairsFin

def pairsEq (J : Type w) [DecidableEq J] : ∀ n, DecidableEq (Pairs J n)
  | 0 => inferInstanceAs (DecidableEq J)
  | n+1 =>
    letI := pairsEq J n
    inferInstanceAs (DecidableEq (Option (Pairs J n)))

attribute [instance] pairsEq

theorem pairs_card (J : Type w) [Fintype J] (n : ℕ) :
    Fintype.card (Pairs J n) = Fintype.card J + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Fintype.card (Option (Pairs J n)) = _
    rw [Fintype.card_option,ih];omega

def iterate : ∀ n, Split k (Extra I n) (Pairs J n)
  | 0 => A
  | n+1 => (iterate n).plus

def iterate_residual : ∀ n, A.residual ≃ (A.iterate n).residual
  | 0 => Equiv.refl _
  | n+1 => (iterate_residual n).trans (A.iterate n).plus_residual

theorem iterate_potential (n : ℕ) :
    (A.iterate n).potential = BRTV.Hyperbolic.iterate A.potential n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (A.iterate n).plus.potential = BRTV.Hyperbolic.add (BRTV.Hyperbolic.iterate A.potential n)
    rw [plus_potential,ih]

theorem iterate_h (n : ℕ) : Contact A.h (A.iterate n).h := by
  induction n with
  | zero => exact Contact.refl _
  | succ n ih => exact ih.trans (A.iterate n).plus_h

theorem iterate_o (n : ℕ) : (A.iterate n).o.isSome = A.o.isSome := by
  induction n with
  | zero => rfl
  | succ n ih => exact (A.iterate n).plus_o.trans ih

theorem iterate_rings (n : ℕ) :
    Nonempty (Hyp (A.iterate n).potential ≃ₐ[k] rings A.potential n) := by
  rw [iterate_potential]
  exact ⟨AlgEquiv.refl⟩

#print axioms pairs_card
#print axioms iterate_residual
#print axioms iterate_potential
#print axioms iterate_h
#print axioms iterate_o
#print axioms iterate_rings

end Split
end HigherReconstruction.Characteristic.K.HExt.Polar
end

