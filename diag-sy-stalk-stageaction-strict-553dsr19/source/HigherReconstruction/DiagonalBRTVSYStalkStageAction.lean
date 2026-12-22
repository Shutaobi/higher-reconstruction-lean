import HigherReconstruction.DiagonalBRTVSYStalkExteriorOneRaw

/-!
# Actual module structures on the iterated normalized stalk carriers

At stage p+1 the module is transported from the kernel of the very
same normalized multiplication applied to the given stage p. The
underlying k-module is the existing recursively defined stage.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.StalkStages

open scoped TensorProduct
open OmegaKernel (actionLinear actualActionLinear transportedModule transportedTower twisted_tmul)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]

/-- The literal carrier stays fixed; we build its compatible R-action. -/
structure OnStage (M : Coh R) (p : ℕ) where
  modR : Module R (stage k M p)
  scalarTower :
    letI : Module R (stage k M p) := modR
    IsScalarTower k R (stage k M p)

private def zeroStage (M : Coh R) : OnStage k M 0 where
  modR := inferInstanceAs (Module R M.M)
  scalarTower := by
    letI : Module R (stage k M 0) := inferInstanceAs (Module R M.M)
    constructor
    intro c r x
    change (c • r) • (show M.M from x) = (algebraMap k R c) • (r • (show M.M from x))
    rw [Algebra.smul_def, mul_smul]

private def nextStage (M : Coh R) (p : ℕ) (A : OnStage k M p) :
    OnStage k M (p+1) := by
  letI : Module R (stage k M p) := A.modR
  letI : IsScalarTower k R (stage k M p) := A.scalarTower
  exact ⟨transportedModule k R (stage k M p), transportedTower k R (stage k M p)⟩

def modules (M : Coh R) (p : ℕ) : OnStage k M p :=
  Nat.rec (motive:=fun n => OnStage k M n) (zeroStage k M) (nextStage k M) p

/-- The original action at zero and the recursively transported action
in each positive stage, curried over the actual k-carrier. -/
def acts (M : Coh R) : (p : ℕ) → R →ₗ[k] Row k M M p
  | 0 => action k M
  | p + 1 =>
      letI : Module R (stage k M p) := (modules k M p).modR
      letI : IsScalarTower k R (stage k M p) := (modules k M p).scalarTower
      actionLinear k R (stage k M p)

private theorem acts_value (M : Coh R) (p : ℕ) (r : R) (x : stage k M p) :
    letI : Module R (stage k M p) := (modules k M p).modR
    acts k M p r x = r • x := by
  cases p <;> rfl

theorem acts_scalar (M : Coh R) (p : ℕ) (c : k) (x : stage k M p) :
    acts k M p (algebraMap k R c) x = c • x := by
  letI : Module R (stage k M p) := (modules k M p).modR
  letI : IsScalarTower k R (stage k M p) := (modules k M p).scalarTower
  exact (acts_value k M p (algebraMap k R c) x).trans
    (IsScalarTower.algebraMap_smul (R:=k) (A:=R) c x)

theorem acts_one (M : Coh R) : acts k M 1 = actualActionLinear k R M := rfl

theorem acts_step (M : Coh R) (p : ℕ) (r a : R) (x : stage k M p) :
    acts k M (p+1) r (letter k a ⊗ₜ[k] x) =
      letter k (r*a) ⊗ₜ[k] x - letter k r ⊗ₜ[k] acts k M p a x := by
  letI : Module R (stage k M p) := (modules k M p).modR
  letI : IsScalarTower k R (stage k M p) := (modules k M p).scalarTower
  change actionLinear k R (stage k M p) r (letter k a ⊗ₜ[k] x) =
    letter k (r*a) ⊗ₜ[k] x - letter k r ⊗ₜ[k] acts k M p a x
  rw [acts_value k M p a x]
  exact twisted_tmul k R (stage k M p) r a x

/-- The front action and the new first merge cancel, at every literal
stage. This is independent of the number of tail bar letters. -/
theorem front_merge (M : Coh R) (p : ℕ) (r a : R) (x : stage k M p) :
    -(acts k M (p+1) r (letter k a ⊗ₜ[k] x)) +
      (show stage k M (p+1) from letter k (r*a) ⊗ₜ[k] x) =
    (show stage k M (p+1) from letter k r ⊗ₜ[k] acts k M p a x) := by
  rw [acts_step]
  abel

#print axioms acts_scalar
#print axioms acts_one
#print axioms front_merge

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.StalkStages
end
