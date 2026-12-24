import HigherReconstruction.PaperJoins.Sec051ActualNativeCrossGammaCofinalLayerBridge
import HigherReconstruction.PaperJoins.Sec051ActualCrossCentreSemilinearInjectiveLifts
import HigherReconstruction.PaperJoins.Sec051ActualGammaEndFromBothInjectives

/- Independence from the actual choice of injective prefix for the SAME
unreduced algebra and the SAME central support. Every genuine comparison
lift induces this same native map on H¹. This is a cohomology comparison,
not a claim that a full-chain homotopy object has been constructed. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt.InjectiveRead
open HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport
universe u
variable {Z B E F G E' F' G' : Type u} [CommRing Z] [IsNoetherianRing Z]
variable [AddCommGroup B] [Module Z B]
variable [AddCommGroup E] [Module Z E] [AddCommGroup F] [Module Z F] [AddCommGroup G] [Module Z G]
variable [AddCommGroup E'] [Module Z E'] [AddCommGroup F'] [Module Z F'] [AddCommGroup G'] [Module Z G']
variable (τ : Z)
variable (j : B →ₗ[Z] E) (f : E →ₗ[Z] F) (g : F →ₗ[Z] G)
variable (hj : Function.Injective j) (h0 : LinearMap.ker f = LinearMap.range j)
variable (h1 : LinearMap.ker g = LinearMap.range f)
variable (j' : B →ₗ[Z] E') (f' : E' →ₗ[Z] F') (g' : F' →ₗ[Z] G')
variable (hj' : Function.Injective j') (h0' : LinearMap.ker f' = LinearMap.range j')
variable (h1' : LinearMap.ker g' = LinearMap.range f')
variable [Module.Injective Z E] [Module.Injective Z E']

def sameModuleNativePrefixComparison51 : H1 τ f g h1 ≃ₗ[Z] H1 τ f' g' h1' :=
  (injectiveTorsionCohomologyEquiv51 τ j f g hj h0 h1).trans
    (injectiveTorsionCohomologyEquiv51 τ j' f' g' hj' h0' h1').symm

theorem sameModuleNativePrefixRead51 (x : H1 τ f g h1) :
    injectiveTorsionCohomologyEquiv51 τ j' f' g' hj' h0' h1'
      (sameModuleNativePrefixComparison51 τ j f g hj h0 h1 j' f' g' hj' h0' h1' x) =
        injectiveTorsionCohomologyEquiv51 τ j f g hj h0 h1 x :=
  (injectiveTorsionCohomologyEquiv51 τ j' f' g' hj' h0' h1').apply_symm_apply _

omit [IsNoetherianRing Z] in
theorem sameNativeClearance51 (t : Z) : t^1 = (RingHom.id Z) t * (1 : Z) := by simp

-- This is the actual induced map of ANY genuine pair of linear
-- comparison lifts of id_B, not an arbitrary isomorphism of H¹ objects.
theorem sameModuleNativePrefixComparisonInduced51
    (u0 : E →ₗ[Z] E') (u1 : F →ₗ[Z] F')
    (huj : ∀ x, u0 (j x) = j' x) (huf : ∀ e, u1 (f e) = f' (u0 e))
    (x : H1 τ f g h1) :
    cofinalGammaH1Map51 (RingHom.id Z) τ τ 1 1 (sameNativeClearance51 τ)
      f g h1 f' g' h1' u0 u1 huf x =
        sameModuleNativePrefixComparison51 τ j f g hj h0 h1 j' f' g' hj' h0' h1' x := by
  apply (injectiveTorsionCohomologyEquiv51 τ j' f' g' hj' h0' h1').injective
  calc
    _ = injectiveTorsionCohomologyEquiv51 τ j f g hj h0 h1 x :=
      cofinalGammaH1MatchesSpecifiedCechMap51 (RingHom.id Z) τ τ 1 1 (sameNativeClearance51 τ)
        j f g hj h0 h1 j' f' g' hj' h0' h1' (LinearMap.id : Module.End Z B)
        u0 u1 huj huf (fun w => w) (by intro n w; simp) x
    _ = _ := (sameModuleNativePrefixRead51 τ j f g hj h0 h1 j' f' g' hj' h0' h1' x).symm

section RealComparison
variable [injF' : Module.Injective Z F']

-- Genuine linear lifts are obtained from actual injectivity, not supplied.
include injF' in
theorem sameModuleNativePrefixComparisonHasLifts51 :
    ∃ (u0 : E →ₗ[Z] E') (u1 : F →ₗ[Z] F')
      (huf : ∀ e, u1 (f e) = f' (u0 e)),
      (∀ x, u0 (j x) = j' x) ∧
      ∀ x, cofinalGammaH1Map51 (RingHom.id Z) τ τ 1 1 (sameNativeClearance51 τ)
        f g h1 f' g' h1' u0 u1 huf x =
          sameModuleNativePrefixComparison51 τ j f g hj h0 h1 j' f' g' hj' h0' h1' x := by
  obtain ⟨u0,u1,huj,huf⟩ := actualFirstTwoSemilinearInjectiveLifts51 (RingEquiv.refl Z)
    j f hj h0 j' f' h0' (LinearMap.id : Module.End Z B)
  exact ⟨u0,u1,huf,huj,
    fun x => sameModuleNativePrefixComparisonInduced51 τ j f g hj h0 h1 j' f' g' hj' h0' h1'
      u0 u1 huj huf x⟩

variable [Module.Injective Z F]

-- Natural for every genuine induced central endomorphism of the same B.
theorem sameModuleNativePrefixComparisonNatural51 (v : Module.End Z B) (x : H1 τ f g h1) :
    sameModuleNativePrefixComparison51 τ j f g hj h0 h1 j' f' g' hj' h0' h1'
      (actualGammaEndFromInjectives51 τ j f g hj h0 h1 v x) =
        actualGammaEndFromInjectives51 τ j' f' g' hj' h0' h1' v
          (sameModuleNativePrefixComparison51 τ j f g hj h0 h1 j' f' g' hj' h0' h1' x) := by
  apply (injectiveTorsionCohomologyEquiv51 τ j' f' g' hj' h0' h1').injective
  calc
    _ = injectiveTorsionCohomologyEquiv51 τ j f g hj h0 h1
          (actualGammaEndFromInjectives51 τ j f g hj h0 h1 v x) :=
      sameModuleNativePrefixRead51 τ j f g hj h0 h1 j' f' g' hj' h0' h1' _
    _ = Loc.onH τ B v (injectiveTorsionCohomologyEquiv51 τ j f g hj h0 h1 x) :=
      actualGammaEndFromInjectives_natural51 τ j f g hj h0 h1 v x
    _ = Loc.onH τ B v
          (injectiveTorsionCohomologyEquiv51 τ j' f' g' hj' h0' h1'
            (sameModuleNativePrefixComparison51 τ j f g hj h0 h1 j' f' g' hj' h0' h1' x)) :=
      congrArg (Loc.onH τ B v) (sameModuleNativePrefixRead51 τ j f g hj h0 h1 j' f' g' hj' h0' h1' x).symm
    _ = _ := (actualGammaEndFromInjectives_natural51 τ j' f' g' hj' h0' h1' v _).symm
end RealComparison

section LiteralOriginalScalarRead
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [Algebra R Z]
variable [Module R B] [IsScalarTower R Z B]
variable (t : R)
attribute [local instance] actualGammaCoeffKModule51 actualCechCoeffKModule51

-- Use exactly the original K→R→Z scalar restriction on BOTH prefixes.
def sameModuleNativePrefixComparisonK51 :
    H1 (algebraMap R Z t) f g h1 ≃ₗ[k] H1 (algebraMap R Z t) f' g' h1' :=
  let e := sameModuleNativePrefixComparison51 (algebraMap R Z t)
    j f g hj h0 h1 j' f' g' hj' h0' h1'
  { toFun := e, invFun := e.symm,
    left_inv := e.left_inv, right_inv := e.right_inv,
    map_add' := e.map_add,
    map_smul' := fun c z => e.map_smul ((algebraMap R Z) (algebraMap k R c)) z }

theorem sameModuleNativePrefixBaseRead51 (x : H1 (algebraMap R Z t) f g h1) :
    actualGammaToBaseCechLinear51 (k:=k) t j' f' g' hj' h0' h1'
      (sameModuleNativePrefixComparisonK51 (k:=k) j f g hj h0 h1 j' f' g' hj' h0' h1' t x) =
        actualGammaToBaseCechLinear51 (k:=k) t j f g hj h0 h1 x := by
  change actualCechAlongOriginalScalars51 (Z:=Z) t
    (injectiveTorsionCohomologyEquiv51 (algebraMap R Z t) j' f' g' hj' h0' h1'
      (sameModuleNativePrefixComparison51 (algebraMap R Z t)
        j f g hj h0 h1 j' f' g' hj' h0' h1' x)) =
    actualCechAlongOriginalScalars51 (Z:=Z) t
      (injectiveTorsionCohomologyEquiv51 (algebraMap R Z t) j f g hj h0 h1 x)
  exact congrArg (actualCechAlongOriginalScalars51 (Z:=Z) t)
    (sameModuleNativePrefixRead51 (algebraMap R Z t) j f g hj h0 h1 j' f' g' hj' h0' h1' x)

-- With the SAME original geometric odd read, its evaluation on both
-- genuine native prefixes is identical on corresponding actual classes.
-- In particular the already checked marked scalar on one prefix is
-- preserved on the other; no comparison of different geometric choices.
variable {H : Type u} [AddCommGroup H] [Module k H]
variable (old : H ≃ₗ[k] (Loc.H t B →ₗ[k] k))

theorem sameModuleNativePrefixMarkedEvaluation51 (x : H) (z : H1 (algebraMap R Z t) f g h1) :
    (old.trans ((actualGammaToBaseCechLinear51 (k:=k) t j f g hj h0 h1).symm.arrowCongr
      (LinearEquiv.refl k k))) x z =
    (old.trans ((actualGammaToBaseCechLinear51 (k:=k) t j' f' g' hj' h0' h1').symm.arrowCongr
      (LinearEquiv.refl k k))) x
      (sameModuleNativePrefixComparisonK51 (k:=k) j f g hj h0 h1 j' f' g' hj' h0' h1' t z) := by
  change old x (actualGammaToBaseCechLinear51 (k:=k) t j f g hj h0 h1 z) =
    old x (actualGammaToBaseCechLinear51 (k:=k) t j' f' g' hj' h0' h1'
      (sameModuleNativePrefixComparisonK51 (k:=k) j f g hj h0 h1 j' f' g' hj' h0' h1' t z))
  exact congrArg (old x)
    (sameModuleNativePrefixBaseRead51 (k:=k) j f g hj h0 h1 j' f' g' hj' h0' h1' t z).symm
end LiteralOriginalScalarRead

#print axioms sameModuleNativePrefixComparison51
#print axioms sameModuleNativePrefixComparisonInduced51
#print axioms sameModuleNativePrefixComparisonHasLifts51
#print axioms sameModuleNativePrefixComparisonNatural51
#print axioms sameModuleNativePrefixBaseRead51
#print axioms sameModuleNativePrefixMarkedEvaluation51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt.InjectiveRead
end
