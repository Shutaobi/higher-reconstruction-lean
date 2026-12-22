import HigherReconstruction.DiagonalBRTVSYStalkIncomingOne
import HigherReconstruction.DiagonalBRTVSYStalkExteriorOneSquare

/-!
# Boundaries are cycles at the actual first syzygy stage

The equality is local at stage one, and contains no claim about the
later transition system or a singular quotient comparison.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.ExteriorOne

open scoped TensorProduct
open OmegaKernel (actualActionLinear actualModule)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M N : Coh R}

theorem actualAction_mul (N : Coh R) (r a : R) (y : stage k N 1) :
    actualActionLinear k R N r (actualActionLinear k R N a y) =
      actualActionLinear k R N (r*a) y := by
  letI : Module R (stage k N 1) := actualModule k R N
  change r • (a • y) = (r*a) • y
  exact (mul_smul r a y).symm

private theorem stageZeroAction_mul (M : Coh R) (r a : R) (x : stage k M 0) :
    action k M r (action k M a x) = action k M (r*a) x := by
  change r • (a • (show M.M from x)) = (r*a) • (show M.M from x)
  exact (mul_smul r a (show M.M from x)).symm

/-- The literal outgoing differential annihilates the literal incoming
map on all tensor rows at stage one. -/
theorem first_boundary_square :
    (outgoingOne k (M:=M) (N:=N)).comp (incomingOne k) = 0 := by
  apply LinearMap.ext
  intro g
  change differential k (incomingOne k g) = 0
  refine TensorProduct.ext' (M:=Reduced k R) (N:=stage k M 1) ?_
  intro b y
  obtain ⟨r, rfl⟩ := (LinearMap.range (Algebra.linearMap k R)).mkQ_surjective b
  let j : stage k M 1 →ₗ[k] stage k M 2 :=
    TensorProduct.mk k (Reduced k R) (stage k M 1) (letter k r)
  have e : (differential k (incomingOne k g)).comp j = 0 := by
    refine TensorProduct.ext' (M:=Reduced k R) (N:=stage k M 0) ?_
    intro a x
    obtain ⟨s, rfl⟩ := (LinearMap.range (Algebra.linearMap k R)).mkQ_surjective a
    change differential k (incomingOne k g) (letter k r ⊗ₜ[k] (letter k s ⊗ₜ[k] x)) = 0
    simp only [differential_pure, incomingOne_pure, map_sub, actualAction_mul, stageZeroAction_mul]
    abel
  change ((differential k (incomingOne k g)).comp j) y = 0
  rw [e, LinearMap.zero_apply]

#print axioms actualAction_mul
#print axioms first_boundary_square

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.ExteriorOne
end
