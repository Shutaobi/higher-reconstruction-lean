import HigherReconstruction.PaperJoins.Sec051ActualNativeCrossGammaCofinalLayerBridge

/- Compatibility with the *given base-ring Cech coefficient map*, even when
the two bases R,S differ and the prescribed map is only a k-algebra
isomorphism of the ordinary algebras. The true centre-induced cohomology
map and both scalar restrictions are used, not a second coefficient. -/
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
    (α : Z →+* W) (t : R) (s : S) (m : ℕ) (c : W)
    (clear : (algebraMap S W s)^m = α (algebraMap R Z t) * c)
    (j : B →ₗ[Z] E) (f : E →ₗ[Z] F) (g : F →ₗ[Z] G)
    (hj : Function.Injective j) (h0 : LinearMap.ker f = LinearMap.range j)
    (h1 : LinearMap.ker g = LinearMap.range f)
    (j' : B' →ₗ[W] E') (f' : E' →ₗ[W] F') (g' : F' →ₗ[W] G')
    (hj' : Function.Injective j') (h0' : LinearMap.ker f' = LinearMap.range j')
    (h1' : LinearMap.ker g' = LinearMap.range f')
    (v : B →ₛₗ[α] B') (u0 : E →ₛₗ[α] E') (u1 : F →ₛₗ[α] F')
    (huj : ∀ b, u0 (j b)=j' (v b)) (huf : ∀ e, u1 (f e)=f' (u0 e))
    [IsNoetherianRing Z] [Module.Injective Z E] [IsNoetherianRing W] [Module.Injective W E']
attribute [local instance] actualGammaCoeffKModule51 actualCechCoeffKModule51

include huj in
theorem actualCrossGammaMatchesBaseCechRead51 (q : Loc.H t B → Loc.H s B')
    (hq : ∀ (n : ℕ) (b : B), q (Loc.layer t B n b) =
      Loc.layer s B' (m*n) (c^n • v b))
    (z : H1 (algebraMap R Z t) f g h1) :
    actualGammaToBaseCechLinear51 (k:=k) s j' f' g' hj' h0' h1'
      (cofinalGammaH1Map51 α (algebraMap R Z t) (algebraMap S W s) m c clear
        f g h1 f' g' h1' u0 u1 huf z) =
      q (actualGammaToBaseCechLinear51 (k:=k) t j f g hj h0 h1 z) := by
  let ea := actualCechAlongOriginalScalars51 (Z:=Z) (B:=B) t
  let eb := actualCechAlongOriginalScalars51 (Z:=W) (B:=B') s
  let q0 : Loc.H (algebraMap R Z t) B → Loc.H (algebraMap S W s) B' :=
    fun x => eb.symm (q (ea x))
  have hq0 (n : ℕ) (b : B) :
      q0 (Loc.layer (algebraMap R Z t) B n b) =
        Loc.layer (algebraMap S W s) B' (m*n) (c^n • v b) := by
    apply eb.injective
    calc
      _ = q (ea (Loc.layer (algebraMap R Z t) B n b)) := eb.apply_symm_apply _
      _ = q (Loc.layer t B n b) :=
        congrArg q (actualCechAlongOriginalScalars_layer51 (Z:=Z) t n b)
      _ = Loc.layer s B' (m*n) (c^n • v b) := hq n b
      _ = _ := (actualCechAlongOriginalScalars_layer51 (Z:=W) s (m*n) (c^n • v b)).symm
  have h := cofinalGammaH1MatchesSpecifiedCechMap51 α
    (algebraMap R Z t) (algebraMap S W s) m c clear
    j f g hj h0 h1 j' f' g' hj' h0' h1' v u0 u1 huj huf q0 hq0 z
  change eb (injectiveTorsionCohomologyEquiv51 (algebraMap S W s) j' f' g' hj' h0' h1'
    (cofinalGammaH1Map51 α (algebraMap R Z t) (algebraMap S W s) m c clear
      f g h1 f' g' h1' u0 u1 huf z)) =
    q (ea (injectiveTorsionCohomologyEquiv51 (algebraMap R Z t) j f g hj h0 h1 z))
  exact (congrArg eb h).trans (eb.apply_symm_apply _)

#print axioms actualCrossGammaMatchesBaseCechRead51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt.InjectiveRead
end
