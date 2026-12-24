import HigherReconstruction.PaperJoins.Sec051ActualCechAllClassesAndPrincipalExtCoboundaries
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.Torsion
import Mathlib.LinearAlgebra.Isomorphisms

/- Uncompiled. For the actual first three terms of an injective resolution,
compute H¹ of the principal-power torsion subcomplex, with the canonical
positive boundary [e,b,n] ↦ b/tⁿ. No regularity/cancellation for t.
Uses no old categorical Ext object and does not pretend to identify one. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt
open HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport
universe u
variable {Z B E F G : Type u} [CommRing Z]
variable [AddCommGroup B] [Module Z B] [AddCommGroup E] [Module Z E]
variable [AddCommGroup F] [Module Z F] [AddCommGroup G] [Module Z G]

namespace InjectiveRead

abbrev gam (t : Z) (M : Type u) [AddCommGroup M] [Module Z M] :=
  Submodule.torsion' Z M (Submonoid.powers t)

def onGam {M N : Type u} [AddCommGroup M] [Module Z M]
    [AddCommGroup N] [Module Z N] (t : Z) (f : M →ₗ[Z] N) : gam t M →ₗ[Z] gam t N :=
  (f.comp (gam t M).subtype).codRestrict (gam t N) (by
    intro x
    obtain ⟨s,hs⟩ := x.property
    refine ⟨s,?_⟩
    change (s : Z) • f x.val = 0
    change (s : Z) • x.val = 0 at hs
    rw [← f.map_smul,hs,map_zero])

private theorem pow_kills {M : Type u} [AddCommGroup M] [Module Z M]
    (t : Z) (x : gam t M) : ∃ n : ℕ, t^n • (x:M) = 0 := by
  obtain ⟨s,hs⟩ := x.property
  obtain ⟨n,hn⟩ := s.property
  change t^n = (s:Z) at hn
  exact ⟨n, by rw [hn]; exact hs⟩

private theorem power_mem {M : Type u} [AddCommGroup M] [Module Z M]
    (t : Z) (x : M) (n : ℕ) (hx : t^n • x=0) : x ∈ gam t M :=
  ⟨⟨t^n, n, rfl⟩,hx⟩

abbrev Z1 (t : Z) (g : F →ₗ[Z] G) := LinearMap.ker (onGam t g)

section
variable (t : Z) (j : B →ₗ[Z] E) (f : E →ₗ[Z] F) (g : F →ₗ[Z] G)
variable (hj : Function.Injective j) (h0 : LinearMap.ker f = LinearMap.range j) (h1 : LinearMap.ker g = LinearMap.range f)

include h0 in
private theorem complex0 (b : B) : f (j b)=0 := by
  change j b ∈ LinearMap.ker f
  rw [h0]; exact ⟨b,rfl⟩

include h1 in
private theorem complex1 (e : E) : g (f e)=0 := by
  change f e ∈ LinearMap.ker g
  rw [h1]; exact ⟨e,rfl⟩

def d0cycle : gam t E →ₗ[Z] Z1 t g :=
  (onGam t f).codRestrict (Z1 t g) (by
    intro x
    apply Subtype.ext
    exact complex1 f g h1 x.val)

/-- The native degree-one cohomology module of the complex of power-torsion
submodules, on the given j,f,g themselves. -/
abbrev H1 := Z1 t g ⧸ LinearMap.range (d0cycle t f g h1)

private def HasRead (d : Z1 t g) (z : Loc.H t B) : Prop :=
  ∃ (n : ℕ) (e : E) (b : B), f e=d.val.val ∧ j b=t^n • e ∧ Loc.layer t B n b=z

include h0 h1 in
private theorem read_exists (d : Z1 t g) : ∃ z : Loc.H t B, HasRead t j f g d z := by
  have hg : onGam t g d.val = 0 := d.property
  have gd : g d.val.val = 0 := congrArg (fun x : gam t G => x.val) hg
  have hd : d.val.val ∈ LinearMap.range f := by
    rw [←h1]
    exact gd
  obtain ⟨e,he⟩ := hd
  obtain ⟨n,hn⟩ := pow_kills t d.val
  have hk : t^n • e ∈ LinearMap.ker f := by change f (t^n • e)=0; rw [map_smul,he,hn]
  have hm : t^n • e ∈ LinearMap.range j := by rw [←h0]; exact hk
  obtain ⟨b,hb⟩ := hm
  exact ⟨_,n,e,b,he,hb,rfl⟩

include hj h0 in
private theorem read_unique {d : Z1 t g} {x y : Loc.H t B}
    (hx : HasRead t j f g d x) (hy : HasRead t j f g d y) : x=y := by
  obtain ⟨n,e,b,he,hb,rfl⟩ := hx
  obtain ⟨m,e',b',he',hb',rfl⟩ := hy
  have hk : e-e' ∈ LinearMap.ker f := by change f (e-e')=0; rw [map_sub,he,he',sub_self]
  have hm : e-e' ∈ LinearMap.range j := by rw [←h0]; exact hk
  obtain ⟨c,hc⟩ := hm
  have hcross : t^m • b - t^n • b' = t^(n+m) • c := hj (by
    simp only [map_sub, map_smul, hb, hb', hc, smul_sub, ← mul_smul, pow_add,
      mul_comm (t^m) (t^n)])
  calc
    Loc.layer t B n b = Loc.layer t B (n+m) (t^m • b) := actualLayerShift51 t n m b
    _ = Loc.layer t B (n+m) (t^n • b') := by
      rw [←sub_eq_zero,←map_sub,actualLayerZeroEventually51]
      exact ⟨0,c,by simpa only [pow_zero,one_smul] using hcross⟩
    _ = Loc.layer t B m b' := by
      simpa only [Nat.add_comm m n] using (actualLayerShift51 t m n b').symm

private def chooseRead (d : Z1 t g) : Loc.H t B :=
  Classical.choose (read_exists t j f g h0 h1 d)

include hj in
private theorem chosen_eq {d : Z1 t g} {z : Loc.H t B} (h : HasRead t j f g d z) :
    chooseRead t j f g h0 h1 d=z :=
  read_unique t j f g hj h0 (Classical.choose_spec (read_exists t j f g h0 h1 d)) h

/-- Boundary on actual cycles. -/
def boundary51 : Z1 t g →ₗ[Z] Loc.H t B where
  toFun := chooseRead t j f g h0 h1
  map_add' x y := by
    obtain ⟨n,e,b,he,hb,hb'⟩ := Classical.choose_spec (read_exists t j f g h0 h1 x)
    obtain ⟨m,e',b',he',hc,hc'⟩ := Classical.choose_spec (read_exists t j f g h0 h1 y)
    apply chosen_eq t j f g hj h0 h1
    refine ⟨n+m,e+e',t^m • b + t^n • b',?_,?_,?_⟩
    · exact (map_add f _ _).trans (congrArg₂ (·+·) he he')
    · simp only [map_add, map_smul, hb, hc, smul_add, ← mul_smul, pow_add,
          mul_comm (t^m) (t^n)]
    · rw [←Loc.merge,hb',hc']
      rfl
  map_smul' a x := by
    obtain ⟨n,e,b,he,hb,hr⟩ := Classical.choose_spec (read_exists t j f g h0 h1 x)
    apply chosen_eq t j f g hj h0 h1
    refine ⟨n,a • e,a • b,?_,?_,?_⟩
    · exact (f.map_smul a e).trans (congrArg (fun v : F => a • v) he)
    · rw [map_smul,hb,smul_comm]
    · simpa only [RingHom.id_apply, map_smul] using congrArg (fun w : Loc.H t B => a • w) hr

theorem boundary_read51 (d : Z1 t g) (n : ℕ) (e : E) (b : B)
    (he : f e=d.val.val) (hb : j b=t^n • e) :
    boundary51 t j f g hj h0 h1 d = Loc.layer t B n b :=
  chosen_eq t j f g hj h0 h1 ⟨n,e,b,he,hb,rfl⟩

/-- Kernel = actual boundaries of power-torsion elements of E⁰. -/
theorem boundaryKer51 : LinearMap.ker (boundary51 t j f g hj h0 h1) = LinearMap.range (d0cycle t f g h1) := by
  ext d
  constructor
  · intro hd
    obtain ⟨n,e,b,he,hb,hr⟩ := Classical.choose_spec (read_exists t j f g h0 h1 d)
    have hz : Loc.layer t B n b=0 := hr.trans (show boundary51 t j f g hj h0 h1 d = 0 from hd)
    obtain ⟨m,c,hh⟩ := (actualLayerZeroEventually51 t n b).mp hz
    have hl : t^(m+n) • (e-j c)=0 := by
      calc
        _ = j (t^m • b - t^m • (t^n • c)) := by
          simp only [map_sub, map_smul, smul_sub, pow_add, mul_smul, hb]
        _ = 0 := by rw [hh,sub_self,map_zero]
    refine ⟨⟨e-j c,power_mem t (e-j c) (m+n) hl⟩,Subtype.ext (Subtype.ext ?_)⟩
    change f (e-j c)=d.val.val
    rw [map_sub,he,complex0 j f h0,sub_zero]
  · rintro ⟨w,rfl⟩
    obtain ⟨n,hn⟩ := pow_kills t w
    change boundary51 t j f g hj h0 h1 (d0cycle t f g h1 w)=0
    rw [boundary_read51 t j f g hj h0 h1 _ n w.val 0 rfl (by rw [map_zero,hn]),map_zero]

/-- Surjectivity by honest ideal extension into the injective E⁰, not by
assuming that the principal generator acts injectively on the ring or module. -/
theorem boundarySurj51 [IsNoetherianRing Z] [inj : Module.Injective Z E] :
    Function.Surjective (boundary51 t j f g hj h0 h1) := by
  intro z
  obtain ⟨n,b,hb⟩ := Loc.rep t B z
  obtain ⟨s,hs⟩ := everyFractionHasSyzygyLift51 (B:=B) t
  obtain ⟨L,hL⟩ := hs n b
  let D := den t (s+n)
  obtain ⟨h,hh⟩ := inj.out (LinearMap.range D).subtype Subtype.val_injective (j.comp L)
  let e := h 1
  have hden : t^(s+n) • e = j (t^s • b) := by
    calc
      _ = h ((t^(s+n)) • (1:Z)) := (h.map_smul _ _).symm
      _ = j (L ((LinearMap.rangeRestrict D) 1)) := hh ((LinearMap.rangeRestrict D) 1)
      _ = _ := by rw [hL 1,one_smul]
  have killed : t^(s+n) • f e=0 := by rw [←map_smul, hden, complex0 j f h0]
  let x : Z1 t g := ⟨⟨f e,power_mem t _ (s+n) killed⟩,Subtype.ext (complex1 f g h1 e)⟩
  refine ⟨x,?_⟩
  rw [boundary_read51 t j f g hj h0 h1 x (s+n) e (t^s • b) rfl hden.symm,
        Nat.add_comm s n,←actualLayerShift51,hb]

/-- Native Γ-complex H¹ on the first three objects of an injective resolution
identifies with the actual unreduced Cech coefficient, not a regularized one. -/
def injectiveTorsionCohomologyEquiv51 [IsNoetherianRing Z] [Module.Injective Z E] :
    H1 t f g h1 ≃ₗ[Z] Loc.H t B :=
  (Submodule.quotEquivOfEq _ _ (boundaryKer51 t j f g hj h0 h1).symm).trans
    (LinearMap.quotKerEquivOfSurjective (boundary51 t j f g hj h0 h1)
      (boundarySurj51 t j f g hj h0 h1))

/-- Endomorphisms of the original coefficient: compare ANY actual lifted
chain map on representatives. In particular use the injective-resolution
lift of b(-a); the value requires no choice of such a lift on either side. -/
theorem boundaryNaturalEnd51 (v : B →ₗ[Z] B) (u0 : E →ₗ[Z] E) (u1 : F →ₗ[Z] F)
    (huj : ∀ b, u0 (j b)=j (v b)) (huf : ∀ e, u1 (f e)=f (u0 e))
    (d d' : Z1 t g) (hd : d'.val.val=u1 d.val.val) :
    boundary51 t j f g hj h0 h1 d' = Loc.onH t B v (boundary51 t j f g hj h0 h1 d) := by
  obtain ⟨n,e,b,he,hb,_⟩ := Classical.choose_spec (read_exists t j f g h0 h1 d)
  rw [boundary_read51 t j f g hj h0 h1 d n e b he hb,Loc.onH_layer]
  apply boundary_read51 t j f g hj h0 h1 d' n (u0 e) (v b)
  · rw [←huf,he,hd]
  · rw [←huj,hb,map_smul]
#print axioms boundaryKer51
#print axioms boundarySurj51
#print axioms injectiveTorsionCohomologyEquiv51
#print axioms boundaryNaturalEnd51
end
end InjectiveRead
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt
end
