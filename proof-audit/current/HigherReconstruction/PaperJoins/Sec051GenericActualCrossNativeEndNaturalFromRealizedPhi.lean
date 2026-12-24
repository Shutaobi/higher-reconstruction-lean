import HigherReconstruction.PaperJoins.Sec051ActualRealizationOfGivenIntrinsicPhi
import HigherReconstruction.PaperJoins.Sec051ActualGammaEndFromBothInjectives
import HigherReconstruction.PaperJoins.Sec051GenericLiteralCentreCofinalFromStableMap

/- Real cross-centre naturality from actual chain lifts. Only the target
centre's native fraction read is used, at these abstract Z/W types.
No pair of high-dimensional base-ring read equivalences is elaborated. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt.InjectiveRead
open HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport
universe u
variable {Z W : Type u} [CommRing Z] [CommRing W]
variable (α : Z →+* W) (t : Z) (s : W)
variable {B E F G B' E' F' G' : Type u}
variable [AddCommGroup B] [Module Z B] [AddCommGroup E] [Module Z E]
variable [AddCommGroup F] [Module Z F] [AddCommGroup G] [Module Z G]
variable [AddCommGroup B'] [Module W B'] [AddCommGroup E'] [Module W E']
variable [AddCommGroup F'] [Module W F'] [AddCommGroup G'] [Module W G']
variable (j : B →ₗ[Z] E) (f : E →ₗ[Z] F) (g : F →ₗ[Z] G)
variable (hj : Function.Injective j) (h0 : LinearMap.ker f = LinearMap.range j)
variable (h1 : LinearMap.ker g = LinearMap.range f)
variable (j' : B' →ₗ[W] E') (f' : E' →ₗ[W] F') (g' : F' →ₗ[W] G')
variable (hj' : Function.Injective j') (h0' : LinearMap.ker f' = LinearMap.range j')
variable (h1' : LinearMap.ker g' = LinearMap.range f')
variable [Module.Injective Z E] [Module.Injective Z F]
variable [Module.Injective W E'] [Module.Injective W F'] [noethW : IsNoetherianRing W]

section ActualLifts
variable (m : ℕ) (c : W) (clear : s^m = α t * c)
variable (v : B →ₛₗ[α] B') (u0 : E →ₛₗ[α] E') (u1 : F →ₛₗ[α] F')
variable (huj : ∀ b, u0 (j b) = j' (v b)) (huf : ∀ e, u1 (f e) = f' (u0 e))

-- At any actual source class, transform its fraction witness by a
-- genuine lift of a, then by the SAME cross-centre lifts. The numerator
-- square is sufficient for the true canonical action on the target.
include huj noethW in
theorem actualCrossGammaEndNaturalAt51 (a : Module.End Z B) (b : Module.End W B')
    (hcomm : ∀ x, v (a x) = b (v x)) (z : H1 t f g h1) :
    cofinalGammaH1Map51 α t s m c clear f g h1 f' g' h1' u0 u1 huf
      (actualGammaEndFromInjectives51 t j f g hj h0 h1 a z) =
      actualGammaEndFromInjectives51 s j' f' g' hj' h0' h1' b
        (cofinalGammaH1Map51 α t s m c clear f g h1 f' g' h1' u0 u1 huf z) := by
  apply (injectiveTorsionCohomologyEquiv51 s j' f' g' hj' h0' h1').injective
  obtain ⟨d,rfl⟩ := (LinearMap.range (d0cycle t f g h1)).mkQ_surjective z
  obtain ⟨n,e,num,he,hnum⟩ := actualGammaFractionWitnessExists51 t j f g h0 h1 d
  obtain ⟨p0,p1,hpj,hpf,hmap⟩ :=
    actualGammaEndFromInjectives_hasLifts51 t j f g hj h0 h1 a
  rw [hmap]
  let dA := actualGammaCycleMap51 t f g h1 p0 p1 hpf d
  have hea : f (p0 e) = dA.val.val := by
    change f (p0 e) = p1 d.val.val
    rw [←hpf,he]
  have hna : j (a num) = t^n • p0 e := by
    calc
      _ = p0 (j num) := (hpj num).symm
      _ = p0 (t^n • e) := congrArg p0 hnum
      _ = _ := p0.map_smul _ _
  calc
    _ = Loc.layer s B' (m*n) (c^n • v (a num)) :=
      cofinalGammaH1MapFractionRead51 α t s m c clear j f g h1
        j' f' g' hj' h0' h1' v u0 u1 huj huf dA n (p0 e) (a num) hea hna
    _ = Loc.layer s B' (m*n) (b (c^n • v num)) := by
      rw [b.map_smul,hcomm]
    _ = Loc.onH s B' b (Loc.layer s B' (m*n) (c^n • v num)) :=
      (Loc.onH_layer s B' b (m*n) (c^n • v num)).symm
    _ = Loc.onH s B' b
        (injectiveTorsionCohomologyEquiv51 s j' f' g' hj' h0' h1'
          (cofinalGammaH1Map51 α t s m c clear f g h1 f' g' h1' u0 u1 huf
            (actualGammaClass51 t f g h1 d))) :=
      congrArg (Loc.onH s B' b)
        (cofinalGammaH1MapFractionRead51 α t s m c clear j f g h1
          j' f' g' hj' h0' h1' v u0 u1 huj huf d n e num he hnum).symm
    _ = _ := (actualGammaEndFromInjectives_natural51 s j' f' g' hj' h0' h1' b _).symm
end ActualLifts

-- Consume exactly the existing actual realization of a specified phi
-- in genuine cross-centre lifts; no assertion about either base read.
include noethW in
theorem specifiedNativePhiEndNaturalAt51
    (v : B →ₛₗ[α] B') (given : H1 t f g h1 → H1 s f' g' h1')
    (hreal : ∃ (m : ℕ) (c : W) (clear : s^m = α t * c)
      (u0 : E →ₛₗ[α] E') (u1 : F →ₛₗ[α] F')
      (huf : ∀ e, u1 (f e) = f' (u0 e)),
      (∀ x, u0 (j x) = j' (v x)) ∧
      ∀ z, cofinalGammaH1Map51 α t s m c clear f g h1 f' g' h1' u0 u1 huf z = given z)
    (a : Module.End Z B) (b : Module.End W B') (hcomm : ∀ x, v (a x) = b (v x))
    (z : H1 t f g h1) :
    given (actualGammaEndFromInjectives51 t j f g hj h0 h1 a z) =
      actualGammaEndFromInjectives51 s j' f' g' hj' h0' h1' b (given z) := by
  obtain ⟨m,c,clear,u0,u1,huf,huj,hgiven⟩ := hreal
  calc
    _ = cofinalGammaH1Map51 α t s m c clear f g h1 f' g' h1' u0 u1 huf
          (actualGammaEndFromInjectives51 t j f g hj h0 h1 a z) := (hgiven _).symm
    _ = actualGammaEndFromInjectives51 s j' f' g' hj' h0' h1' b
          (cofinalGammaH1Map51 α t s m c clear f g h1 f' g' h1' u0 u1 huf z) :=
      actualCrossGammaEndNaturalAt51 α t s j f g hj h0 h1
        j' f' g' hj' h0' h1' m c clear v u0 u1 huj huf a b hcomm z
    _ = _ := congrArg (actualGammaEndFromInjectives51 s j' f' g' hj' h0' h1' b) (hgiven z)

#print axioms actualCrossGammaEndNaturalAt51
#print axioms specifiedNativePhiEndNaturalAt51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt.InjectiveRead

namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
attribute [local instance] originalCentreAlgebra51
universe u
variable {k : Type u} [Field k]
variable (R S : Type u) [CommRing R] [CommRing S]
variable {A B : Type u} [Ring A] [Algebra R A] [Algebra k A]
variable [Ring B] [Algebra S B] [Algebra k B] (phi : A ≃ₐ[k] B)

-- The literal central numerator of the given ordinary phi intertwines
-- genuine b(-a), by its ring multiplication, with no geometry premise.
theorem actualCentrePhiNumeratorSandwichPoint51 (a b x : A) :
    actualCentrePhiNumeratorFromAlgebraEquiv51 R S phi
      (originalCentralSandwichLinear51 R A a b x) =
      originalCentralSandwichLinear51 S B (phi a) (phi b)
        (actualCentrePhiNumeratorFromAlgebraEquiv51 R S phi x) := by
  change phi (b*(x*a)) = phi b*(phi x*phi a)
  simp only [map_mul]

#print axioms actualCentrePhiNumeratorSandwichPoint51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
