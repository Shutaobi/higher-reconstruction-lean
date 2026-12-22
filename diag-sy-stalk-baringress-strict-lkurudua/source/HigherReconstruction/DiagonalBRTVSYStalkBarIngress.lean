import HigherReconstruction.DiagonalBRTVSYStalkStalkComplex
import HigherReconstruction.DiagonalBRTVSYStalkOmegaKernel

/-!
# Closed arity-zero comparison on the actual normalized bar tensors

The augmentation cochain of the actual stalk map is formed before any
dg quotient. The bar boundary from degree -1 to zero is the literal
outer R-linear extension of the existing reduced-letter correction
(Chen--Wang §7.1); evaluation at outer unit is the actual (7.2) readback.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BarIngress

open scoped TensorProduct
open DiagonalTower (Chain)

universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]

local instance stalkR (M : Coh R) : Module R (stage k M 0) :=
  inferInstanceAs (Module R M.M)

local instance stalkTower (M : Coh R) : IsScalarTower k R (stage k M 0) where
  smul_assoc c r x := by
    change (c • r) • (show M.M from x) =
      (algebraMap k R c) • (r • (show M.M from x))
    rw [Algebra.smul_def, mul_smul]

abbrev BarZero (M : Coh R) := R ⊗[k] stage k M 0
abbrev BarOne (M : Coh R) := R ⊗[k] stage k M 1

def degreeMinusBoundary (M : Coh R) : BarOne k M →ₗ[R] BarZero k M :=
  (OmegaKernel.mu k R (BarZero k M)).comp
    (TensorProduct.AlgebraTensorModule.map (R:=k) (A:=R) (LinearMap.id : R →ₗ[R] R)
      (OmegaKernel.back k R (stage k M 0)))

theorem boundary_tmul (M : Coh R) (r : R) (u : stage k M 1) :
    degreeMinusBoundary k M (r ⊗ₜ[k] u) = r • OmegaKernel.back k R (stage k M 0) u := rfl

theorem boundary_pure (M : Coh R) (r a : R) (x : stage k M 0) :
    degreeMinusBoundary k M (r ⊗ₜ[k] (letter k a ⊗ₜ[k] x)) =
      (r * a) ⊗ₜ[k] x - r ⊗ₜ[k] (a • x) := by
  rw [boundary_tmul, OmegaKernel.back_tmul, smul_sub]
  change (r * a) ⊗ₜ[k] x - (r * 1) ⊗ₜ[k] (a • x) = _
  rw [mul_one]

private theorem back_mu_zero (M : Coh R) (u : stage k M 1) :
    OmegaKernel.mu k R (stage k M 0) (OmegaKernel.back k R (stage k M 0) u) = 0 := by
  have h := (OmegaKernel.encode k R (stage k M 0) u).property
  exact LinearMap.mem_ker.mp ((Submodule.restrictScalars_mem k _ _).mp h)

variable {M N : Coh R}

/-- The R-linear extension of a k-linear zero-arity row in (7.2). -/
def extend (g : Row k M N 0) : BarZero k M →ₗ[R] N.M :=
  (OmegaKernel.mu k R (stage k N 0)).comp
    (TensorProduct.AlgebraTensorModule.map (R:=k) (A:=R) (LinearMap.id : R →ₗ[R] R) g)

theorem extend_pure (g : Row k M N 0) (r : R) (x : stage k M 0) :
    extend k g (r ⊗ₜ[k] x) = r • (show N.M from g x) := rfl

/-- Read the degree-one Hom differential δ(f)=−f·d at outer unit.
The barred word is kept on the actual reduced tensor carrier. -/
def barCoface (f : BarZero k M →ₗ[R] N.M) : FaceOne k M N :=
  let g : BarOne k M →ₗ[R] stage k N 0 := -(f.comp (degreeMinusBoundary k M))
  (g.restrictScalars k).comp (TensorProduct.mk k R (stage k M 1) 1)

/-- The bar and normalized differentials agree on every input of the
literal first coface, for arbitrary coefficient row rather than only
for rows that are already closed. -/
theorem whole_bar_coface (g : Row k M N 0) :
    barCoface k (extend k g) = outgoingZero k g := by
  refine TensorProduct.ext' (M:=Reduced k R) (N:=stage k M 0) ?_
  intro a x
  obtain ⟨r, rfl⟩ := (LinearMap.range (Algebra.linearMap k R)).mkQ_surjective a
  change -(extend k g (degreeMinusBoundary k M ((1:R) ⊗ₜ[k] (letter k r ⊗ₜ[k] x)))) = _
  rw [boundary_pure, one_mul, map_sub, extend_pure, extend_pure, one_smul]
  change -(r • (show N.M from g x) - (show N.M from g (action k M r x))) =
    (show N.M from g (action k M r x)) - r • (show N.M from g x)
  abel

def thetaBar (a : Chain (StalkComplex.single M) (StalkComplex.single N)) :
    BarZero k M →ₗ[R] N.M :=
  (a.app 0).comp (OmegaKernel.mu k R (stage k M 0))

theorem thetaBar_pure (a : Chain (StalkComplex.single M) (StalkComplex.single N))
    (r : R) (x : stage k M 0) :
    thetaBar k a (r ⊗ₜ[k] x) = r • (a.app 0) x := by
  change (a.app 0) (OmegaKernel.mu k R (stage k M 0) (r ⊗ₜ[k] x)) =
    r • (a.app 0) x
  rw [OmegaKernel.mu_tmul, map_smul]

private theorem thetaZero_value (a : Chain (StalkComplex.single M) (StalkComplex.single N))
    (x : stage k M 0) :
    (show N.M from StalkComplex.thetaZero k a x) = (show N.M from (a.app 0) x) :=
  atZero_apply k (M:=M) (N:=N) (show M.M →ₗ[R] N.M from a.app 0) (show M.M from x)

/-- The ordinary chain map is sent to the actual R-linear bar extension
of its length-zero Yoneda representative, as in (7.2). -/
theorem thetaBar_extend (a : Chain (StalkComplex.single M) (StalkComplex.single N)) :
    thetaBar k a = extend k (StalkComplex.thetaZero k a) := by
  refine TensorProduct.AlgebraTensorModule.ext (R:=k) (A:=R)
    (M:=R) (N:=stage k M 0) (P:=stage k N 0) ?_
  intro r x
  calc
    thetaBar k a (r ⊗ₜ[k] x) = r • (a.app 0) x := thetaBar_pure k a r x
    _ = r • (show N.M from StalkComplex.thetaZero k a x) :=
      congrArg (fun z : N.M => r • z) (thetaZero_value k a x).symm
    _ = extend k (StalkComplex.thetaZero k a) (r ⊗ₜ[k] x) :=
      (extend_pure k (StalkComplex.thetaZero k a) r x).symm

theorem thetaBar_closed (a : Chain (StalkComplex.single M) (StalkComplex.single N)) :
    (thetaBar k a).comp (degreeMinusBoundary k M) = 0 := by
  refine TensorProduct.AlgebraTensorModule.ext (R:=k) (A:=R)
    (M:=R) (N:=stage k M 1) (P:=stage k N 0) ?_
  intro r u
  change (a.app 0) (OmegaKernel.mu k R (stage k M 0)
    (degreeMinusBoundary k M (r ⊗ₜ[k] u))) = 0
  rw [boundary_tmul, map_smul, back_mu_zero, smul_zero, map_zero]

theorem thetaBar_read (a : Chain (StalkComplex.single M) (StalkComplex.single N))
    (x : stage k M 0) :
    thetaBar k a ((1:R) ⊗ₜ[k] x) =
      (show N.M from StalkComplex.thetaZero k a x) := by
  calc
    thetaBar k a ((1:R) ⊗ₜ[k] x) = (1:R) • (a.app 0) x := thetaBar_pure k a 1 x
    _ = (show N.M from (a.app 0) x) := one_smul _ _
    _ = (show N.M from StalkComplex.thetaZero k a x) := (thetaZero_value k a x).symm

#print axioms boundary_pure
#print axioms whole_bar_coface
#print axioms thetaBar_extend
#print axioms thetaBar_closed
#print axioms thetaBar_pure
#print axioms thetaBar_read

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BarIngress
end
