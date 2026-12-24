import HigherReconstruction.JWAction
import HigherReconstruction.PaperJoins.Sec051IntrinsicExtPrincipalSyzygyFromEveryFraction

/- Uncompiled, after the lightweight first syzygy probe. Unlike the old
Loc.layer_zero, these statements include arbitrary coefficient torsion. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt
open HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport
universe u
variable {Z B : Type u} [CommRing Z] [AddCommGroup B] [Module Z B]

theorem actualLayerZeroEventually51 (t : Z) (n : ℕ) (x : B) :
    Loc.layer t B n x = 0 ↔
      ∃ (r : ℕ) (y : B), t^r • x = t^r • (t^n • y) := by
  change Submodule.Quotient.mk (LocalizedModule.mk x (Loc.den t n)) = (0 : Loc.H t B) ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨y,hy⟩
    change LocalizedModule.mk y (1 : Loc.S t) = LocalizedModule.mk x (Loc.den t n) at hy
    obtain ⟨s,hs⟩ := LocalizedModule.mk_eq.mp hy
    obtain ⟨r,hr⟩ := s.property
    change (s : Z) • (t^n • y) = (s : Z) • ((1:Z) • x) at hs
    rw [one_smul] at hs
    refine ⟨r,y,?_⟩
    change t^r = (s : Z) at hr
    rw [hr]
    exact hs.symm
  · rintro ⟨r,y,h⟩
    refine ⟨y,LocalizedModule.mk_eq.mpr ⟨Loc.den t r,?_⟩⟩
    change t^r • (t^n • y) = t^r • ((1:Z) • x)
    rw [one_smul]
    exact h.symm

theorem actualLayerShift51 (t : Z) (n r : ℕ) (x : B) :
    Loc.layer t B n x = Loc.layer t B (n+r) (t^r • x) := by
  apply congrArg (Loc.project t B)
  apply LocalizedModule.mk_eq.mpr
  refine ⟨1,?_⟩
  change (1:Z) • (t^(n+r) • x) = (1:Z) • (t^n • (t^r • x))
  simp only [one_smul]
  rw [pow_add,mul_smul]

/-- Native unreduced Cech class is represented by an honest principal-ideal
syzygy map. The target is the actual previously built Loc.H. -/
theorem actualEveryCechClassIsPrincipalExtension51 [IsNoetherianRing Z] (t : Z) (z : Loc.H t B) :
    ∃ (j : ℕ) (L : (LinearMap.range (den t j)) →ₗ[Z] B),
      Loc.layer t B j (L ((LinearMap.rangeRestrict (den t j)) 1)) = z := by
  obtain ⟨n,x,hx⟩ := Loc.rep t B z
  obtain ⟨r,h⟩ := everyFractionHasSyzygyLift51 (B:=B) t
  obtain ⟨L,hL⟩ := h n x
  refine ⟨r+n,L,?_⟩
  rw [hL 1,one_smul,Nat.add_comm r n,← actualLayerShift51,hx]

/-- A representative dies in Cech iff a TRANSITION of its principal-ideal
hom is the restriction of a degree-zero cochain. The test is on every
multiple in the ideal, not just an equality in a chosen presentation. -/
theorem actualZeroIffEventuallyCoboundary51 (t : Z) (n : ℕ)
    (L : (LinearMap.range (den t n)) →ₗ[Z] B) :
    Loc.layer t B n (L ((LinearMap.rangeRestrict (den t n)) 1)) = 0 ↔
      ∃ (r : ℕ) (y : B), ∀ a : Z,
        t^r • L ((LinearMap.rangeRestrict (den t n)) a) = (t^(n+r)*a) • y := by
  let u := (LinearMap.rangeRestrict (den t n))
  have val (a : Z) : L (u a) = a • L (u 1) := by
    calc
      L (u a) = L (u (a • (1 : Z))) := by simp
      _ = a • L (u 1) := by rw [u.map_smul,L.map_smul]
  rw [actualLayerZeroEventually51]
  constructor
  · rintro ⟨r,y,h⟩
    refine ⟨r,y,fun a => ?_⟩
    change t^r • L (u a) = _
    calc
      _ = a • (t^r • L (u 1)) := by rw [val, smul_comm]
      _ = a • (t^r • (t^n • y)) := congrArg (fun v : B => a • v) h
      _ = (t^(n+r)*a) • y := by
        simp only [←mul_smul,pow_add]
        congr 1
        ring
  · rintro ⟨r,y,h⟩
    refine ⟨r,y,?_⟩
    calc
      _ = (t^(n+r)*1) • y := h 1
      _ = t^r • (t^n • y) := by rw [mul_one,Nat.add_comm n r,pow_add,mul_smul]
#print axioms actualEveryCechClassIsPrincipalExtension51
#print axioms actualZeroIffEventuallyCoboundary51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt
end
