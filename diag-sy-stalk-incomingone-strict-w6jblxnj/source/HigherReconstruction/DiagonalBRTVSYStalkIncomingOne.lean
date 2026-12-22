import HigherReconstruction.DiagonalBRTVSYStalkExteriorOneRaw

/-!
# The actual normalized incoming d₁⁻¹

At syzygy stage one, filtration zero has total degree minus one.
Chen–Wang §7.1 gives the target action minus the source action,
with no middle multiplication term.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.ExteriorOne

open scoped TensorProduct
open OmegaKernel (actualActionLinear actualActionLinear_scalar)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M N : Coh R}

private def rawIncoming (g : Tail k M N) : R →ₗ[k] Tail k M N where
  toFun a := (actualActionLinear k R N a).comp g - g.comp (action k M a)
  map_add' a b := by
    change (actualActionLinear k R N (a+b)).comp g - g.comp (action k M (a+b)) =
      ((actualActionLinear k R N a).comp g - g.comp (action k M a)) +
      ((actualActionLinear k R N b).comp g - g.comp (action k M b))
    simp only [map_add, LinearMap.add_comp, LinearMap.comp_add]
    abel
  map_smul' c a := by
    change (actualActionLinear k R N (c • a)).comp g - g.comp (action k M (c • a)) =
      c • ((actualActionLinear k R N a).comp g - g.comp (action k M a))
    simp only [map_smul, LinearMap.smul_comp, LinearMap.comp_smul, smul_sub]

theorem incoming_unit (g : Tail k M N) (c : k) :
    rawIncoming k g (algebraMap k R c) = 0 := by
  apply LinearMap.ext
  intro x
  change actualActionLinear k R N (algebraMap k R c) (g x) -
    g (action k M (algebraMap k R c) x) = 0
  have hx : action k M (algebraMap k R c) x = c • x := rfl
  rw [actualActionLinear_scalar, hx, g.map_smul, sub_self]

private def reducedIncoming (g : Tail k M N) : Reduced k R →ₗ[k] Tail k M N :=
  (LinearMap.range (Algebra.linearMap k R)).liftQ
    (R₂:=k) (M₂:=Tail k M N) (τ₁₂:=RingHom.id k) (rawIncoming k g) (by
      intro a ha
      obtain ⟨c, rfl⟩ := LinearMap.mem_range.mp ha
      exact (LinearMap.mem_ker (f:=rawIncoming k g)).mpr (incoming_unit k g c))

private def incomingAt (g : Tail k M N) : Row k M N 1 :=
  TensorProduct.lift (R:=k) (R₂:=k) (M:=Reduced k R) (N:=stage k M 0)
    (P₂:=stage k N 1) (σ₁₂:=RingHom.id k) (reducedIncoming k g)

private theorem incomingAt_pure (g : Tail k M N) (a : R) (x : stage k M 0) :
    incomingAt k g (letter k a ⊗ₜ[k] x) =
      actualActionLinear k R N a (g x) - g (action k M a x) := by
  calc
    incomingAt k g (letter k a ⊗ₜ[k] x) = reducedIncoming k g (letter k a) x :=
      TensorProduct.lift.tmul (f':=reducedIncoming k g) (letter k a) x
    _ = rawIncoming k g a x := rfl
    _ = _ := rfl

/-- The incoming map on literal carriers, as a k-linear map in the
arbitrary degree-minus-one row. -/
def incomingOne : Tail k M N →ₗ[k] Row k M N 1 where
  toFun := incomingAt k
  map_add' g h := by
    refine TensorProduct.ext' (M:=Reduced k R) (N:=stage k M 0) ?_
    intro b x
    obtain ⟨a, rfl⟩ := (LinearMap.range (Algebra.linearMap k R)).mkQ_surjective b
    change incomingAt k (g+h) (letter k a ⊗ₜ[k] x) =
      incomingAt k g (letter k a ⊗ₜ[k] x) + incomingAt k h (letter k a ⊗ₜ[k] x)
    simp only [incomingAt_pure, LinearMap.add_apply, map_add]
    abel
  map_smul' c g := by
    refine TensorProduct.ext' (M:=Reduced k R) (N:=stage k M 0) ?_
    intro b x
    obtain ⟨a, rfl⟩ := (LinearMap.range (Algebra.linearMap k R)).mkQ_surjective b
    change incomingAt k (c • g) (letter k a ⊗ₜ[k] x) = c • incomingAt k g (letter k a ⊗ₜ[k] x)
    simp only [incomingAt_pure, map_smul, LinearMap.smul_apply, smul_sub]

theorem incomingOne_pure (g : Tail k M N) (a : R) (x : stage k M 0) :
    incomingOne k g (letter k a ⊗ₜ[k] x) =
      actualActionLinear k R N a (g x) - g (action k M a x) :=
  incomingAt_pure k g a x

#print axioms incoming_unit
#print axioms incomingOne
#print axioms incomingOne_pure

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.ExteriorOne
end
