import HigherReconstruction.PaperJoins.Sec051ActualResolutionH1ToBaseCechWithOriginalAction

/- Uncompiled alternate elaboration path: place the entire actual observation
telescope in an abstract centre. These transparent Props contain precisely the
three previous theorem statements, not substitute semantic conditions. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt.InjectiveRead
open HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport
universe u
variable {k R Z B E F G : Type u} [Field k] [CommRing R] [CommRing Z]
    [Algebra k R] [Algebra R Z]
    [AddCommGroup B] [Module R B] [Module Z B] [IsScalarTower R Z B]
    [AddCommGroup E] [Module Z E] [AddCommGroup F] [Module Z F] [AddCommGroup G] [Module Z G]

/-- These two helpers are the same definitions in the direct profiling branch.
Use one branch only. -/
def actualGammaFractionWitness51 (τ : Z) (j : B →ₗ[Z] E) (f : E →ₗ[Z] F) (g : F →ₗ[Z] G)
    (d : Z1 τ g) (n : ℕ) (e : E) (b : B) : Prop :=
  f e=d.val.val ∧ j b=τ^n • e
def actualGammaClass51 (τ : Z) (f : E →ₗ[Z] F) (g : F →ₗ[Z] G)
    (h1 : LinearMap.ker g = LinearMap.range f) (d : Z1 τ g) : H1 τ f g h1 :=
  Submodule.Quotient.mk d

variable (t : R) (j : B →ₗ[Z] E) (f : E →ₗ[Z] F) (g : F →ₗ[Z] G)
    (hj : Function.Injective j) (h0 : LinearMap.ker f=LinearMap.range j)
    (h1 : LinearMap.ker g=LinearMap.range f)
attribute [local instance] actualGammaCoeffKModule51 actualCechCoeffKModule51

/-- Exact observation of all actual representatives and all actual induced
maps. Each is on the native kernel/range quotient, not an auxiliary carrier. -/
def ActualGammaReadLaws51 (read : H1 (algebraMap R Z t) f g h1 ≃ₗ[k] Loc.H t B) : Prop :=
    (∀ (d : Z1 (algebraMap R Z t) g) (n : ℕ) (e : E) (b : B),
      actualGammaFractionWitness51 (algebraMap R Z t) j f g d n e b →
        read (actualGammaClass51 (algebraMap R Z t) f g h1 d) = Loc.layer t B n b) ∧
    (∀ (v : B →ₗ[Z] B) (u0 : E →ₗ[Z] E) (u1 : F →ₗ[Z] F)
      (_huj : ∀ (b : B), u0 (j b)=j (v b)) (huf : ∀ (e : E), u1 (f e)=f (u0 e))
      (z : H1 (algebraMap R Z t) f g h1),
        read (actualGammaH1Map51 (algebraMap R Z t) f g h1 u0 u1 huf z) =
          Loc.onH t B (v.restrictScalars R) (read z))

theorem actualGammaReadLawsCanonical51 [IsNoetherianRing Z] [Module.Injective Z E] :
    ActualGammaReadLaws51 t j f g h1 (actualGammaToBaseCechLinear51 (k:=k) t j f g hj h0 h1) :=
  ⟨fun d n e b h => actualGammaToBaseCechRead51 (k:=k) t j f g hj h0 h1 d n e b h.1 h.2,
    fun v u0 u1 huj huf z =>
      actualGammaToBaseCechNatural51 (k:=k) t j f g hj h0 h1 v u0 u1 huj huf z⟩

variable {H : Type u} [AddCommGroup H] [Module k H]
/-- Precisely the original marked evaluation on every actual Γ quotient
class represented by d, together with its actual lifts e and b. -/
def ActualGammaMarkedReadLaw51
    (dual : H ≃ₗ[k] (H1 (algebraMap R Z t) f g h1 →ₗ[k] k))
    (mark : H → ℕ → B → k) : Prop :=
  ∀ (x : H) (d : Z1 (algebraMap R Z t) g) (n : ℕ) (e : E) (b : B),
    actualGammaFractionWitness51 (algebraMap R Z t) j f g d n e b →
      dual x (actualGammaClass51 (algebraMap R Z t) f g h1 d) = mark x n b

theorem actualGammaMarkedReadFromOld51
    (read : H1 (algebraMap R Z t) f g h1 ≃ₗ[k] Loc.H t B)
    (hr : ActualGammaReadLaws51 t j f g h1 read)
    (old : H ≃ₗ[k] (Loc.H t B →ₗ[k] k))
    (mark : H → ℕ → B → k) (hm : ∀ x n b, old x (Loc.layer t B n b) = mark x n b) :
    ActualGammaMarkedReadLaw51 t j f g h1
      (old.trans (read.symm.arrowCongr (LinearEquiv.refl k k))) mark := by
  intro x d n e b h
  change old x (read (actualGammaClass51 (algebraMap R Z t) f g h1 d)) = _
  rw [hr.1 d n e b h]
  exact hm x n b

#print axioms actualGammaReadLawsCanonical51
#print axioms actualGammaMarkedReadFromOld51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt.InjectiveRead
end
