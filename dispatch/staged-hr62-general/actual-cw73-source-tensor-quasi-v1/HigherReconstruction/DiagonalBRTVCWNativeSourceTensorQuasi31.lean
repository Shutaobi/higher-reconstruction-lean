import HigherReconstruction.DiagonalFieldTensorConeQuasi31
import HigherReconstruction.DiagonalBRTVCWBoundedSourceTensor

/-! The native source tensor of Chen–Wang's normalized row carries
each actual native quasi-isomorphism to a k-linear quasi-isomorphism
in every arity. The first step is only restriction of scalars; each
subsequent step is tensor by the unchanged reduced algebra. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSourceTensor
open DiagonalTower (Chain Quasi)
open DiagonalEnriched.FieldLeftTensor31 (leftTensorChain31 leftTensorChain_quasi31)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B : BoundedCoh R}

theorem sourceChain_quasi31 (f : Chain A.cochain B.cochain) (h : Quasi f) :
    ∀ p : ℕ, Quasi (sourceChain k (A:=A) (B:=B) p f) := by
  intro p
  induction p with
  | zero =>
    constructor
    · intro q y hy
      exact h.lift q y hy
    · intro q x hx hb
      exact h.detect q x hx hb
  | succ p ih =>
    change Quasi (leftTensorChain31 (Reduced k R) (sourceChain k (A:=A) (B:=B) p f))
    exact leftTensorChain_quasi31 (Reduced k R) _ ih

#print axioms sourceChain_quasi31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSourceTensor
end
