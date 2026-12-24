import HigherReconstruction.PaperJoins.Sec051ActualGammaReadLawsAndMarkedDual

/- The actual Γ^1 map under a cofinal change of central parameter and a
semilinear lifted numerator map. The induced map is built from the native
torsion subcomplex and quotient; not transported by chosen comparisons. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt.InjectiveRead
open HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport
universe u
variable {Z W : Type u} [CommRing Z] [CommRing W]
    (α : Z →+* W) (t : Z) (s : W) (m : ℕ) (c : W)
    (clear : s^m = α t * c)

section Powers
variable {X Y : Type u} [AddCommGroup X] [Module Z X] [AddCommGroup Y] [Module W Y]

include clear in
theorem cofinalSemilinearPowerRead51 (u : X →ₛₗ[α] Y) (x : X) (n : ℕ) :
    s^(m*n) • u x = c^n • u (t^n • x) := by
  rw [pow_mul,clear,mul_pow,mul_comm (α t ^ n) (c^n),←map_pow α t n,
    mul_smul,←u.map_smulₛₗ]

def cofinalGammaOnMap51 (u : X →ₛₗ[α] Y) : gam t X →ₛₗ[α] gam s Y :=
  (u.comp (gam t X).subtype).codRestrict (gam s Y) (by
    intro x
    obtain ⟨a,ha⟩ := x.property
    obtain ⟨n,hn⟩ := a.property
    change t^n = (a:Z) at hn
    have hx : t^n • x.val = 0 := by rw [hn]; exact ha
    refine ⟨⟨s^(m*n),m*n,rfl⟩,?_⟩
    change s^(m*n) • u x.val = 0
    rw [cofinalSemilinearPowerRead51 α t s m c clear u x.val n,hx,map_zero,smul_zero])
end Powers

section ActualComplexes
variable {B E F G B' E' F' G' : Type u}
    [AddCommGroup B] [Module Z B] [AddCommGroup E] [Module Z E]
    [AddCommGroup F] [Module Z F] [AddCommGroup G] [Module Z G]
    [AddCommGroup B'] [Module W B'] [AddCommGroup E'] [Module W E']
    [AddCommGroup F'] [Module W F'] [AddCommGroup G'] [Module W G']
    (j : B →ₗ[Z] E) (f : E →ₗ[Z] F) (g : F →ₗ[Z] G)
    (hj : Function.Injective j) (h0 : LinearMap.ker f = LinearMap.range j)
    (h1 : LinearMap.ker g = LinearMap.range f)
    (j' : B' →ₗ[W] E') (f' : E' →ₗ[W] F') (g' : F' →ₗ[W] G')
    (hj' : Function.Injective j') (h0' : LinearMap.ker f' = LinearMap.range j')
    (h1' : LinearMap.ker g' = LinearMap.range f')
    (v : B →ₛₗ[α] B') (u0 : E →ₛₗ[α] E') (u1 : F →ₛₗ[α] F')
    (huj : ∀ b, u0 (j b)=j' (v b)) (huf : ∀ e, u1 (f e)=f' (u0 e))

-- Real map of actual cycles, derived from exactness of both original rows.
def cofinalGammaCycleMap51 : Z1 t g →ₛₗ[α] Z1 s g' :=
  ((cofinalGammaOnMap51 α t s m c clear u1).comp (Z1 t g).subtype).codRestrict (Z1 s g') (by
    intro d
    have hg : onGam t g d.val = 0 := d.property
    have hd : g d.val.val=0 := congrArg (fun x : gam t G => x.val) hg
    have hr : d.val.val ∈ LinearMap.range f := by rw [←h1]; exact hd
    obtain ⟨e,he⟩ := hr
    have hfe : f' (u0 e) ∈ LinearMap.ker g' := by rw [h1']; exact ⟨u0 e,rfl⟩
    apply Subtype.ext
    change g' (u1 d.val.val)=0
    rw [←he,huf]
    exact hfe)

-- Real map on the quotient by actual image boundaries.
def cofinalGammaH1Map51 : H1 t f g h1 →ₛₗ[α] H1 s f' g' h1' :=
  (LinearMap.range (d0cycle t f g h1)).mapQ (LinearMap.range (d0cycle s f' g' h1'))
    (cofinalGammaCycleMap51 α t s m c clear f g h1 f' g' h1' u0 u1 huf) (by
      rintro d ⟨e,rfl⟩
      exact ⟨cofinalGammaOnMap51 α t s m c clear u0 e,
        Subtype.ext (Subtype.ext (huf e.val).symm)⟩)

-- Every actual source cycle has an actual numerator and denominator witness.
include h0 h1 in
theorem actualGammaFractionWitnessExists51 (d : Z1 t g) :
    ∃ (n : ℕ) (e : E) (b : B), actualGammaFractionWitness51 t j f g d n e b := by
  have hg : onGam t g d.val = 0 := d.property
  have hd : g d.val.val = 0 := congrArg (fun x : gam t G => x.val) hg
  have hr : d.val.val ∈ LinearMap.range f := by rw [←h1]; exact hd
  obtain ⟨e,he⟩ := hr
  obtain ⟨a,ha⟩ := d.val.property
  obtain ⟨n,hn⟩ := a.property
  change t^n = (a:Z) at hn
  have hn' : t^n • d.val.val = 0 := by rw [hn]; exact ha
  have hk : t^n • e ∈ LinearMap.ker f := by
    change f (t^n • e)=0
    rw [map_smul,he,hn']
  have hm : t^n • e ∈ LinearMap.range j := by rw [←h0]; exact hk
  obtain ⟨b,hb⟩ := hm
  exact ⟨n,e,b,he,hb⟩

variable [IsNoetherianRing W] [Module.Injective W E']

/- On each actual source witness [d,e,b,n], the chain-induced target read
is the *literal* cofinal fraction (c^n v(b))/s^(mn). -/
include huj in
theorem cofinalGammaH1MapFractionRead51 (d : Z1 t g) (n : ℕ) (e : E) (b : B)
    (he : f e=d.val.val) (hb : j b=t^n • e) :
    injectiveTorsionCohomologyEquiv51 s j' f' g' hj' h0' h1'
      (cofinalGammaH1Map51 α t s m c clear f g h1 f' g' h1' u0 u1 huf
        (actualGammaClass51 t f g h1 d)) =
      Loc.layer s B' (m*n) (c^n • v b) := by
  let D := cofinalGammaCycleMap51 α t s m c clear f g h1 f' g' h1' u0 u1 huf d
  have e1 : f' (u0 e) = D.val.val := by
    change f' (u0 e) = u1 d.val.val
    rw [←huf,he]
  have b1 : j' (c^n • v b) = s^(m*n) • u0 e := by
    calc
      _ = c^n • j' (v b) := j'.map_smul _ _
      _ = c^n • u0 (j b) := congrArg (fun x : E' => c^n • x) (huj b).symm
      _ = c^n • u0 (t^n • e) := congrArg (fun x : E => c^n • u0 x) hb
      _ = _ := (cofinalSemilinearPowerRead51 α t s m c clear u0 e n).symm
  change injectiveTorsionCohomologyEquiv51 s j' f' g' hj' h0' h1' (Submodule.Quotient.mk D) = _
  exact (actualGammaEquivOnClass51 s j' f' g' hj' h0' h1' D).trans
    (boundary_read51 s j' f' g' hj' h0' h1' D (m*n) (u0 e) (c^n • v b) e1 b1)

variable [IsNoetherianRing Z] [Module.Injective Z E]
/- A previously specified map of Čech coefficients is the actual cohomology
map, as soon as it has the literal same cofinal fraction rule. Holds for
ANY genuine lifted chain maps u0,u1. No equality of geometric calibrations. -/
include huj in
theorem cofinalGammaH1MatchesSpecifiedCechMap51 (q : Loc.H t B → Loc.H s B')
    (hq : ∀ (n : ℕ) (b : B), q (Loc.layer t B n b) =
      Loc.layer s B' (m*n) (c^n • v b))
    (z : H1 t f g h1) :
    injectiveTorsionCohomologyEquiv51 s j' f' g' hj' h0' h1'
      (cofinalGammaH1Map51 α t s m c clear f g h1 f' g' h1' u0 u1 huf z) =
      q (injectiveTorsionCohomologyEquiv51 t j f g hj h0 h1 z) := by
  obtain ⟨d,rfl⟩ := (LinearMap.range (d0cycle t f g h1)).mkQ_surjective z
  obtain ⟨n,e,b,he,hb⟩ := actualGammaFractionWitnessExists51 t j f g h0 h1 d
  calc
    _ = Loc.layer s B' (m*n) (c^n • v b) :=
      cofinalGammaH1MapFractionRead51 α t s m c clear j f g h1
        j' f' g' hj' h0' h1' v u0 u1 huj huf d n e b he hb
    _ = q (Loc.layer t B n b) := (hq n b).symm
    _ = _ := congrArg q ((actualGammaEquivOnClass51 t j f g hj h0 h1 d).trans
      (boundary_read51 t j f g hj h0 h1 d n e b he hb)).symm

#print axioms cofinalGammaH1Map51
#print axioms cofinalGammaH1MapFractionRead51
#print axioms cofinalGammaH1MatchesSpecifiedCechMap51
end ActualComplexes
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt.InjectiveRead
end
