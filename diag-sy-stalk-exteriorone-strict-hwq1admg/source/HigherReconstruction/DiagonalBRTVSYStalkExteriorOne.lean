import HigherReconstruction.DiagonalBRTVSYStalkExteriorOneRaw

/-!
# The twice-normalized stage-one degree-zero exterior differential

Both scalar-unit letters are quotiented separately. No representatives
are chosen by the descended maps. The output is on the literal
second tensor carrier of the existing stalk, not a proxy model.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.ExteriorOne

open scoped TensorProduct
open OmegaKernel (actualActionLinear)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M N : Coh R}

private def q (R : Type u) [CommRing R] [Algebra k R] : Submodule k R :=
  LinearMap.range (Algebra.linearMap k R)

private def firstReduced (g : Row k M N 1) : Reduced k R →ₗ[k] R →ₗ[k] Tail k M N :=
  (q k R).liftQ (R₂:=k) (M₂:=R →ₗ[k] Tail k M N) (τ₁₂:=RingHom.id k) (raw k g) (by
    intro r hr
    obtain ⟨c, rfl⟩ := LinearMap.mem_range.mp hr
    exact (LinearMap.mem_ker (f:=raw k g)).mpr (raw_kills_first k g c))

private theorem firstReduced_pure (g : Row k M N 1) (r : R) :
    firstReduced k g (letter k r) = raw k g r := rfl

private theorem firstReduced_second_unit (g : Row k M N 1) (c : k) :
    (firstReduced k g).flip (algebraMap k R c) = 0 := by
  apply LinearMap.ext
  intro a
  obtain ⟨r, rfl⟩ := (LinearMap.range (Algebra.linearMap k R)).mkQ_surjective a
  change (firstReduced k g).flip (algebraMap k R c) (letter k r) = 0
  rw [LinearMap.flip_apply, firstReduced_pure]
  exact raw_kills_second k g r c

private def twiceReducedFlip (g : Row k M N 1) :
    Reduced k R →ₗ[k] Reduced k R →ₗ[k] Tail k M N :=
  (q k R).liftQ (R₂:=k) (M₂:=Reduced k R →ₗ[k] Tail k M N) (τ₁₂:=RingHom.id k)
    (firstReduced k g).flip (by
      intro r hr
      obtain ⟨c, rfl⟩ := LinearMap.mem_range.mp hr
      exact (LinearMap.mem_ker (f:=(firstReduced k g).flip)).mpr (firstReduced_second_unit k g c))

/-- The actual two-variable normalized coface, in the original order. -/
def twiceReduced (g : Row k M N 1) :
    Reduced k R →ₗ[k] Reduced k R →ₗ[k] Tail k M N :=
  (twiceReducedFlip k g).flip

theorem twiceReduced_pure (g : Row k M N 1) (r a : R) :
    twiceReduced k g (letter k r) (letter k a) = raw k g r a := rfl

private def inner (g : Row k M N 1) :
    Reduced k R →ₗ[k] stage k M 1 →ₗ[k] stage k N 1 :=
  (TensorProduct.uncurry k (Reduced k R) (stage k M 0) (stage k N 1)).comp
    (twiceReduced k g)

/-- The literal outgoing degree-one cochain of any stage-one
degree-zero row, with the first two normalized letters consumed. -/
def differential (g : Row k M N 1) : stage k M 2 →ₗ[k] stage k N 1 :=
  TensorProduct.lift (R:=k) (R₂:=k) (M:=Reduced k R) (N:=stage k M 1)
    (P₂:=stage k N 1) (σ₁₂:=RingHom.id k) (inner k g)

theorem differential_pure (g : Row k M N 1) (r a : R) (x : stage k M 0) :
    differential k g (letter k r ⊗ₜ[k] (letter k a ⊗ₜ[k] x)) =
      -(actualActionLinear k R N r (g (letter k a ⊗ₜ[k] x))) +
        g (letter k (r*a) ⊗ₜ[k] x) - g (letter k r ⊗ₜ[k] action k M a x) := by
  calc
    differential k g (letter k r ⊗ₜ[k] (letter k a ⊗ₜ[k] x)) =
        inner k g (letter k r) (letter k a ⊗ₜ[k] x) :=
      TensorProduct.lift.tmul (f':=inner k g) (letter k r) (letter k a ⊗ₜ[k] x)
    _ = twiceReduced k g (letter k r) (letter k a) x :=
      TensorProduct.uncurry_apply (twiceReduced k g (letter k r)) (letter k a) x
    _ = raw k g r a x :=
      congrArg (fun F : Tail k M N => F x) (twiceReduced_pure k g r a)
    _ = _ := raw_pure k g r a x

#print axioms twiceReduced_pure
#print axioms differential_pure

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.ExteriorOne
end
