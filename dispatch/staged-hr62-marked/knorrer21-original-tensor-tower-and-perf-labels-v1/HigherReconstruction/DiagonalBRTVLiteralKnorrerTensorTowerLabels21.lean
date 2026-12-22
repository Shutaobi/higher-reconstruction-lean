import HigherReconstruction.DiagonalKnorrerStep

/-! The exact iterated object of the original hyperbolic tensor
route on the literal finite parity labels. Do not obtain an object by
choosing totality of the route: the double matrix, parity, and order of
the two newly adjoined variables are fixed by the original Knörrer map. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Hyperbolic
open FormalDiagonalHessian PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] [Fintype I]
variable {F : P k I}

def literalKnorrerTensorTowerLabel21 (x : Z2.Label F) :
    (m : ℕ) → Z2.Label (iterate F m)
  | 0 => x
  | m+1 => Z2.Knorrer.obj (inclusion k (Extra I m))
      (pair (k:=k) (I:=Extra I m) false) (pair (k:=k) (I:=Extra I m) true)
      (literalKnorrerTensorTowerLabel21 x m)

theorem literalKnorrerTensorTower_carries21 [DecidableEq I] (K : Periodicity k)
    (hn : F ≠ 0) (sq : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
    (x : Z2.Label F) (m : ℕ) :
    (tower K hn sq m).carries x (literalKnorrerTensorTowerLabel21 x m) := by
  induction m with
  | zero => exact ⟨Table.Match.refl _ x⟩
  | succ m ih =>
      refine ⟨literalKnorrerTensorTowerLabel21 x m, ih, ?_⟩
      exact ⟨Table.Match.refl _ (literalKnorrerTensorTowerLabel21 x (m+1))⟩

#print axioms literalKnorrerTensorTowerLabel21
#print axioms literalKnorrerTensorTower_carries21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Hyperbolic
end
