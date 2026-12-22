import HigherReconstruction.DiagonalBRTVCoh
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# The actual finite-stalk Yoneda arrow and its transition representatives

Only the degree-zero stalk fragment of Chen–Wang §7.1 and §9 is
constructed here. The reduced letters are R/(k·1), not R/m.
No quotient comparison, invertibility or abstract projection is an input.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk

open scoped TensorProduct
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]

/-- The literal cokernel of the scalar-unit map k → R. -/
abbrev Reduced (R : Type u) [CommRing R] [Algebra k R] :=
  R ⧸ LinearMap.range (Algebra.linearMap k R)

abbrev letter (r : R) : Reduced k R :=
  (LinearMap.range (Algebra.linearMap k R)).mkQ r

/-- The same module carrier, restricted along the actual algebra map. -/
abbrev stalk (M : Coh R) : ModuleCat.{u} k :=
  letI : Module k M.M := Module.compHom M.M (algebraMap k R)
  ModuleCat.of k M.M

/-- Underlying tensor carriers of the suspended noncommutative
syzygies of a stalk. The carrier at stage n is concentrated at -n. -/
def stage (M : Coh R) : ℕ → ModuleCat.{u} k
  | 0 => stalk k M
  | n + 1 => ModuleCat.of k (Reduced k R ⊗[k] stage M n)

/-- In target shift -n, total Yoneda degree zero has filtration
degree n. This is its pre-colimit, pre-cohomology carrier. -/
abbrev Row (M N : Coh R) (n : ℕ) :=
  stage k M n →ₗ[k] stage k N n

variable {M N T : Coh R}

/-- The filtration-zero cochain of the actual R-linear module arrow. -/
def atZero : (M.M →ₗ[R] N.M) →+ Row k M N 0 where
  toFun f :=
    { toFun := fun x => f x
      map_add' := f.map_add
      map_smul' := fun a x => by
        change f ((algebraMap k R a) • (show M.M from x)) =
          (algebraMap k R a) • f (show M.M from x)
        exact f.map_smul _ _ }
  map_zero' := LinearMap.ext fun _ => rfl
  map_add' _ _ := LinearMap.ext fun _ => rfl

@[simp] theorem atZero_apply (f : M.M →ₗ[R] N.M) (x : M.M) :
    atZero k (M:=M) (N:=N) f x = f x := rfl

theorem atZero_scalar (a : k) (f : M.M →ₗ[R] N.M) :
    atZero k (M:=M) (N:=N) (algebraMap k R a • f) = a • atZero k (M:=M) (N:=N) f :=
  LinearMap.ext fun _ => rfl

@[simp] theorem atZero_id :
    atZero k (M:=M) (N:=M) (LinearMap.id : M.M →ₗ[R] M.M) = LinearMap.id :=
  LinearMap.ext fun _ => rfl

theorem atZero_comp (f : M.M →ₗ[R] N.M) (g : N.M →ₗ[R] T.M) :
    atZero k (M:=M) (N:=T) (g.comp f) =
      (atZero k (M:=N) (N:=T) g).comp (atZero k (M:=M) (N:=N) f) :=
  LinearMap.ext fun _ => rfl

/-- Formula (9.1) in total degree zero: exactly a new left reduced
letter, with sign +1. This is not a diagonal action on Ω_nc. -/
def transition (n : ℕ) : Row k M N n →ₗ[k] Row k M N (n+1) :=
  LinearMap.lTensorHom (Reduced k R)

@[simp] theorem transition_pure (n : ℕ) (f : Row k M N n) (a : Reduced k R)
    (x : stage k M n) :
    transition k n f (a ⊗ₜ[k] x) = a ⊗ₜ[k] f x := rfl

@[simp] theorem transition_id (n : ℕ) :
    transition k n (LinearMap.id : Row k M M n) = LinearMap.id :=
  LinearMap.lTensor_id _ _

theorem transition_comp (n : ℕ) (f : Row k M N n) (g : Row k N T n) :
    transition k (M:=M) (N:=T) n (g.comp f) =
      (transition k (M:=N) (N:=T) n g).comp (transition k (M:=M) (N:=N) n f) := by
  change (g.comp f).lTensor (Reduced k R) =
    (g.lTensor (Reduced k R)).comp (f.lTensor (Reduced k R))
  exact LinearMap.lTensor_comp (Reduced k R) (g := g) (f := f)

/-- The same actual module map read after n signed (here, even)
transition steps. -/
def atStage : (n : ℕ) → (M.M →ₗ[R] N.M) →+ Row k M N n
  | 0 => atZero k
  | n + 1 => (transition k n).toAddMonoidHom.comp (atStage n)

@[simp] theorem atStage_zero (f : M.M →ₗ[R] N.M) :
    atStage k (M:=M) (N:=N) 0 f = atZero k (M:=M) (N:=N) f := rfl

@[simp] theorem atStage_next (n : ℕ) (f : M.M →ₗ[R] N.M) :
    atStage k (M:=M) (N:=N) (n+1) f = transition k n (atStage k (M:=M) (N:=N) n f) := rfl

theorem atStage_scalar (n : ℕ) (a : k) (f : M.M →ₗ[R] N.M) :
    atStage k (M:=M) (N:=N) n (algebraMap k R a • f) = a • atStage k (M:=M) (N:=N) n f := by
  induction n with
  | zero => exact atZero_scalar k a f
  | succ n ih => simp only [atStage_next, ih, map_smul]

@[simp] theorem atStage_id (n : ℕ) :
    atStage k (M:=M) (N:=M) n (LinearMap.id : M.M →ₗ[R] M.M) = LinearMap.id := by
  induction n with
  | zero => exact atZero_id k
  | succ n ih => rw [atStage_next, ih, transition_id]

theorem atStage_comp (n : ℕ) (f : M.M →ₗ[R] N.M) (g : N.M →ₗ[R] T.M) :
    atStage k (M:=M) (N:=T) n (g.comp f) =
      (atStage k (M:=N) (N:=T) n g).comp (atStage k (M:=M) (N:=N) n f) := by
  induction n with
  | zero => exact atZero_comp k f g
  | succ n ih => simp only [atStage_next, ih, transition_comp]

/-- The literal representative [Θ(f[0]); 0] before taking any
colimit-identification or cohomology. -/
def representative (f : M.M →ₗ[R] N.M) : Σ n, Row k M N n :=
  ⟨0, atZero k (M:=M) (N:=N) f⟩

/-- First transition of the actual map, evaluated on a represented
reduced pure tensor. -/
theorem first_pure (f : M.M →ₗ[R] N.M) (r : R) (x : M.M) :
    atStage k (M:=M) (N:=N) 1 f (letter k r ⊗ₜ[k] (show stage k M 0 from x)) =
      letter k r ⊗ₜ[k] (show stage k N 0 from f x) := rfl

#print axioms atZero_scalar
#print axioms atZero_id
#print axioms atZero_comp
#print axioms transition_pure
#print axioms transition_comp
#print axioms atStage_scalar
#print axioms atStage_id
#print axioms atStage_comp
#print axioms representative
#print axioms first_pure

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk
end
