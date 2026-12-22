import HigherReconstruction.DiagonalBRTVSYStalkExteriorOne
import HigherReconstruction.DiagonalBRTVSYStalkHZeroIngress

/-!
# The first actual signed transition square

Extend the already checked pure-generator calculation to the actual
tensor carriers. This is the first square, not an all-stage assertion.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.ExteriorOne

open scoped TensorProduct
open OmegaKernel (actualActionLinear actualActionLinear_pure)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M N : Coh R}

private theorem extTwo (F G : stage k M 2 →ₗ[k] stage k N 1)
    (h : ∀ (r a : R) (x : stage k M 0),
      F (letter k r ⊗ₜ[k] (letter k a ⊗ₜ[k] x)) =
        G (letter k r ⊗ₜ[k] (letter k a ⊗ₜ[k] x))) : F = G := by
  refine TensorProduct.ext' (M:=Reduced k R) (N:=stage k M 1) ?_
  intro b y
  obtain ⟨r, rfl⟩ := (LinearMap.range (Algebra.linearMap k R)).mkQ_surjective b
  let j : stage k M 1 →ₗ[k] stage k M 2 :=
    TensorProduct.mk k (Reduced k R) (stage k M 1) (letter k r)
  have e : F.comp j = G.comp j := by
    refine TensorProduct.ext' (M:=Reduced k R) (N:=stage k M 0) ?_
    intro a x
    obtain ⟨s, rfl⟩ := (LinearMap.range (Algebra.linearMap k R)).mkQ_surjective a
    exact h r s x
  exact LinearMap.congr_fun e y

/-- The degree-one outgoing differential is linear in the arbitrary
stage-one degree-zero normalized cochain. -/
def outgoingOne :
    Row k M N 1 →ₗ[k] (stage k M 2 →ₗ[k] stage k N 1) where
  toFun := differential k
  map_add' g h := by
    refine extTwo k _ _ ?_
    intro r a x
    simp only [differential_pure, LinearMap.add_apply, map_add]
    abel
  map_smul' c g := by
    refine extTwo k _ _ ?_
    intro r a x
    simp only [differential_pure, LinearMap.smul_apply, map_smul, smul_neg, smul_add, smul_sub, RingHom.id_apply]

theorem first_chain_square (g : Row k M N 0) :
    outgoingOne k (transition k 0 g) = signedOneTransition k (outgoingZero k g) := by
  refine extTwo k _ _ ?_
  intro r a x
  change differential k (transition k 0 g) (letter k r ⊗ₜ[k] (letter k a ⊗ₜ[k] x)) =
    signedOneTransition k (outgoingZero k g) (letter k r ⊗ₜ[k] (letter k a ⊗ₜ[k] x))
  rw [differential_pure]
  have h :
      actualActionLinear k R N r (transition k 0 g (letter k a ⊗ₜ[k] x)) =
        omegaOnPure k N r a (show N.M from g x) := by
    rw [transition_pure]
    exact actualActionLinear_pure k R N r a (g x)
  rw [h]
  exact HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.first_chain_square_pure k g r a x

/-- Exact equality of the two composites of normalized stage maps. -/
theorem first_chain_square_map :
    (outgoingOne k (M:=M) (N:=N)).comp (transition k 0) =
      (signedOneTransition k (M:=M) (N:=N)).comp (outgoingZero k) :=
  LinearMap.ext (first_chain_square k)

#print axioms outgoingOne
#print axioms first_chain_square_map

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.ExteriorOne
end
