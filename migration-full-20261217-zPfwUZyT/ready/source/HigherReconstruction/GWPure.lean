import HigherReconstruction.GWClosed

/-!
# A cyclic potential of one weight has weight-homogeneous partial derivatives
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.Moser
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree sumCuts_add sumCuts_mul_left sumCuts_mul_right)
open scoped TensorProduct Classical
universe u
variable {k J : Type u} [Field k]

namespace Weights
open Chain
variable {w : J → ℕ}

/-- A statement on cyclic classes, not a monomial-support restriction on the representative. -/
def Pure (w : J → ℕ) (P : Series k J) (m : ℕ) : Prop :=
  ∀ d, d ≠ m → ∀ n, trace k J (piece w d P n) = 0

theorem piece_deriv (w : J → ℕ) (P : Series k J) (d : ℕ) (i : J) :
    piece w d (dCyc (order J) i P) = dCyc (order J) i (piece w (d+w i) P) := by
  funext n
  unfold piece scale dCyc
  rw [coeffScale_commutes]
  simp

theorem pure_partial {P : Series k J} {m : ℕ} (h : Pure w P m)
    (d : ℕ) (i : J) (hd : d+w i ≠ m) :
    piece w d (dCyc (order J) i P) = 0 := by
  rw [piece_deriv]
  funext n
  change deriv k i _ = 0
  rw [←cyclicDeriv_trace,h _ hd,map_zero]

theorem pure_same {P : Series k J} {m : ℕ} (h : Pure w P m)
    (d : ℕ) (i : J) (hd : d+w i = m) :
    piece w d (dCyc (order J) i P) = dCyc (order J) i P := by
  funext n
  apply Finsupp.ext
  intro u
  rw [piece_eval]
  split
  · rfl
  · next he =>
    have hne : wt w u + w i ≠ m := by omega
    have ht := congrArg (fun Q : Series k J => Q n u) (pure_partial h _ i hne)
    dsimp only at ht
    rw [piece_eval,if_pos rfl] at ht
    exact ht.symm

#print axioms pure_partial
#print axioms pure_same
end Weights
end HigherReconstruction.PCDual.GZ.Jacobi
