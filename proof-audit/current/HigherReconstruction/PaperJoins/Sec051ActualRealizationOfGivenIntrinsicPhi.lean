import HigherReconstruction.PaperJoins.Sec051ActualCrossCentreSemilinearInjectiveLifts
import HigherReconstruction.PaperJoins.Sec051ActualNativeCrossGammaSameBaseCechMap

/- A specified map of intrinsic coefficient spaces is the actual induced
semilinear H¹ map, not just an equivalent choice: one constructs real
chain lifts and compares their read. No geometric normalization premise. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt.InjectiveRead
open HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport
universe u
variable {k R S Z W : Type u} [Field k] [CommRing R] [CommRing S] [CommRing Z] [CommRing W]
    [Algebra k R] [Algebra k S] [Algebra R Z] [Algebra S W]
    {B E F G B' E' F' G' : Type u}
    [AddCommGroup B] [Module R B] [Module Z B] [IsScalarTower R Z B]
    [AddCommGroup E] [Module Z E] [AddCommGroup F] [Module Z F] [AddCommGroup G] [Module Z G]
    [AddCommGroup B'] [Module S B'] [Module W B'] [IsScalarTower S W B']
    [AddCommGroup E'] [Module W E'] [AddCommGroup F'] [Module W F'] [AddCommGroup G'] [Module W G']
    (α : Z ≃+* W) (t : R) (s : S)
    (j : B →ₗ[Z] E) (f : E →ₗ[Z] F) (g : F →ₗ[Z] G)
    (hj : Function.Injective j) (h0 : LinearMap.ker f = LinearMap.range j)
    (h1 : LinearMap.ker g = LinearMap.range f)
    (j' : B' →ₗ[W] E') (f' : E' →ₗ[W] F') (g' : F' →ₗ[W] G')
    (hj' : Function.Injective j') (h0' : LinearMap.ker f' = LinearMap.range j')
    (h1' : LinearMap.ker g' = LinearMap.range f')
    [IsNoetherianRing Z] [Module.Injective Z E] [IsNoetherianRing W]
    [Module.Injective W E'] [injF' : Module.Injective W F']
attribute [local instance] actualGammaCoeffKModule51 actualCechCoeffKModule51

include injF' in
theorem realizeSpecifiedGammaMapByActualLifts51 (v : B →ₛₗ[α.toRingHom] B')
    (q : Loc.H t B → Loc.H s B')
    (given : H1 (algebraMap R Z t) f g h1 → H1 (algebraMap S W s) f' g' h1')
    (hgiven : ∀ z, actualGammaToBaseCechLinear51 (k:=k) s j' f' g' hj' h0' h1' (given z) =
      q (actualGammaToBaseCechLinear51 (k:=k) t j f g hj h0 h1 z))
    (hcof : ∃ (m : ℕ) (c : W),
      (algebraMap S W s)^m = α (algebraMap R Z t) * c ∧
      ∀ (n : ℕ) (b : B), q (Loc.layer t B n b) = Loc.layer s B' (m*n) (c^n • v b)) :
    ∃ (m : ℕ) (c : W)
      (clear : (algebraMap S W s)^m = α (algebraMap R Z t) * c)
      (u0 : E →ₛₗ[α.toRingHom] E') (u1 : F →ₛₗ[α.toRingHom] F')
      (huf : ∀ e, u1 (f e)=f' (u0 e)),
      (∀ b, u0 (j b)=j' (v b)) ∧
      ∀ z : H1 (algebraMap R Z t) f g h1,
        cofinalGammaH1Map51 α.toRingHom (algebraMap R Z t) (algebraMap S W s) m c clear
          f g h1 f' g' h1' u0 u1 huf z = given z := by
  obtain ⟨m,c,clear,hq⟩ := hcof
  obtain ⟨u0,u1,huj,huf⟩ := actualFirstTwoSemilinearInjectiveLifts51 α j f hj h0 j' f' h0' v
  refine ⟨m,c,clear,u0,u1,huf,huj,?_⟩
  intro z
  apply (actualGammaToBaseCechLinear51 (k:=k) s j' f' g' hj' h0' h1').injective
  exact (actualCrossGammaMatchesBaseCechRead51 (k:=k) α.toRingHom t s m c clear
    j f g hj h0 h1 j' f' g' hj' h0' h1' v u0 u1 huj huf q hq z).trans (hgiven z).symm

#print axioms realizeSpecifiedGammaMapByActualLifts51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt.InjectiveRead
end
