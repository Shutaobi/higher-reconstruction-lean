import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Koszul elimination for the actual x,z,y parameters

Use the iterated formal power series ring k[[y]][[z]][[x]]. No
comparison of topologies or summability assertion is needed. The
ordered Koszul coordinates are (1,xz,xy,zy) in even exterior degree and
(x,z,y,xzy) in odd exterior degree; labels here refer to basis axes.
-/
noncomputable section
namespace HigherReconstruction.AbsoluteFixture.XZ
universe u
variable {R : Type u} [CommRing R] {k : Type u} [Field k]

structure Regular (x z y : R) : Prop where
  cancel : ∀ {r s : R}, x*r = x*s → r=s
  second : ∀ {r s : R}, z*r = x*s → ∃ t, r=x*t
  third : ∀ {r s t : R}, y*r = x*s+z*t → ∃ a b, r=x*a+z*b

abbrev Four (R : Type u) := R × R × R × R

def ke (x z y : R) (v : Four R) : Four R :=
  (-z*v.2.1-y*v.2.2.1, x*v.2.1-y*v.2.2.2, x*v.2.2.1+z*v.2.2.2, 0)

def ko (x z y : R) (v : Four R) : Four R :=
  (x*v.1+z*v.2.1+y*v.2.2.1, y*v.2.2.2, -z*v.2.2.2,x*v.2.2.2)

theorem ke_ko (x z y : R) (v : Four R) : ke x z y (ko x z y v) = 0 := by
  simp [ke,ko,Prod.ext_iff]; constructor <;> try constructor
  all_goals ring

theorem ko_ke (x z y : R) (v : Four R) : ko x z y (ke x z y v) = 0 := by
  simp [ke,ko,Prod.ext_iff]; ring

variable {x z y : R}

theorem ke_kernel (hr : Regular x z y) {v : Four R} (h : ke x z y v = 0) :
    ∃ w, v = (v.1,y*w,-z*w,x*w) := by
  rcases v with ⟨c,a,b,d⟩
  have ha : x*a-y*d=0 := congrArg (fun t : Four R => t.2.1) h
  have hb : x*b+z*d=0 := congrArg (fun t : Four R => t.2.2.1) h
  have hzd : z*d=x*(-b) := by linear_combination hb
  obtain ⟨w,hw⟩ := hr.second hzd
  subst d
  have ea : a=y*w := hr.cancel (by linear_combination ha)
  have eb : b= -z*w := hr.cancel (by linear_combination hb)
  exact ⟨w, by rw [ea,eb]⟩

theorem ko_exact (hr : Regular x z y) {v : Four R} :
    ko x z y v = 0 ↔ ∃ w, ke x z y w = v := by
  constructor
  · intro h
    rcases v with ⟨p,q,r,w⟩
    have hw : x*w = 0 := congrArg (fun t : Four R => t.2.2.2) h
    have h₀ : w=0 := hr.cancel (hw.trans (mul_zero x).symm)
    have h₁ : x*p+z*q+y*r=0 := congrArg Prod.fst h
    have hyr : y*r=x*(-p)+z*(-q) := by linear_combination h₁
    obtain ⟨u,v,huv⟩ := hr.third hyr
    subst r
    have hq : z*(q+y*v) = x*(-p-y*u) := by linear_combination h₁
    obtain ⟨a,ha⟩ := hr.second hq
    have eq : x*a-y*v=q := by linear_combination -ha
    have ep : -z*a-y*u=p := hr.cancel (by linear_combination -h₁ + z*ha)
    exact ⟨(0,a,u,v),by simp only [ke,ep,eq,h₀]⟩
  · rintro ⟨w,rfl⟩; exact ko_ke _ _ _ _

/-- Structure of a coefficient field transversal with its residue map. -/
structure Residue (k : Type u) [Field k] (x z y : R) where
  out : R →+* k
  inc : k →+* R
  section_eq : ∀ c, out (inc c) = c
  exact : ∀ r, out r = 0 ↔ ∃ a b c, r=x*a+z*b+y*c

theorem ke_exact (hr : Regular x z y) (ρ : Residue k x z y) {v : Four R} :
    ke x z y v = 0 ∧ ρ.out v.1 = 0 ↔ ∃ w, ko x z y w = v := by
  constructor
  · rintro ⟨hv,hc⟩
    obtain ⟨w,hw⟩ := ke_kernel hr hv
    obtain ⟨a,b,c,h⟩ := (ρ.exact v.1).mp hc
    exact ⟨(a,b,c,w), by rw [hw]; simp [ko,← h]⟩
  · rintro ⟨w,rfl⟩
    exact ⟨ke_ko _ _ _ _,(ρ.exact _).mpr ⟨w.1,w.2.1,w.2.2.1,rfl⟩⟩

open PowerSeries
abbrev R3 (k : Type u) [Field k] := PowerSeries (PowerSeries (PowerSeries k))

def X₁ (k : Type u) [Field k] : R3 k := X
def X₂ (k : Type u) [Field k] : R3 k := C X
def X₃ (k : Type u) [Field k] : R3 k := C (C X)

theorem xyz_regular (k : Type u) [Field k] : Regular (X₁ k) (X₂ k) (X₃ k) := by
  constructor
  · exact fun h => X_mul_cancel h
  · intro r s h
    change (C X : R3 k) * r = X*s at h
    have h₁ := congrArg constantCoeff h
    simp at h₁
    have h₂ : constantCoeff r = 0 := X_mul_cancel (by rw [h₁,mul_zero])
    exact X_dvd_iff.mpr h₂
  · intro r s t h
    change (C (C X) : R3 k) * r = X*s + C X*t at h
    have h₁ := congrArg constantCoeff h
    simp at h₁
    have h₂ := congrArg constantCoeff h₁
    simp at h₂
    have h₃ : constantCoeff (constantCoeff r) = 0 := X_mul_cancel (by rw [h₂,mul_zero])
    obtain ⟨b,hb⟩ := X_dvd_iff.mpr h₃
    have hr : constantCoeff (r-C X*C b) = 0 := by simp [hb]
    obtain ⟨a,ha⟩ := X_dvd_iff.mpr hr
    exact ⟨a,C b,(sub_eq_iff_eq_add.mp ha)⟩

def out3 : R3 k →+* k := constantCoeff.comp (constantCoeff.comp constantCoeff)
def inc3 : k →+* R3 k := C.comp (C.comp C)

theorem peel {A : Type u} [CommRing A] (f : PowerSeries A) :
    ∃ g, f = X*g + C (constantCoeff f) := by
  have h : constantCoeff (f - C (constantCoeff f)) = 0 := by simp
  obtain ⟨g,hg⟩ := X_dvd_iff.mpr h
  exact ⟨g,sub_eq_iff_eq_add.mp hg⟩

def xyz_residue (k : Type u) [Field k] : Residue k (X₁ k) (X₂ k) (X₃ k) where
  out := out3
  inc := inc3
  section_eq c := by simp [out3,inc3]
  exact r := by
    change out3 r = 0 ↔ ∃ a b c, r=X*a+C X*b+C (C X)*c
    constructor
    · intro hr
      change constantCoeff (constantCoeff (constantCoeff r)) = 0 at hr
      obtain ⟨a,ha⟩ := peel r
      obtain ⟨b,hb⟩ := peel (constantCoeff r)
      obtain ⟨c,hc⟩ := X_dvd_iff.mpr hr
      refine ⟨a,C b,C (C c),?_⟩
      calc
        r = X*a+C (constantCoeff r) := ha
        _ = _ := by rw [hb,hc]; simp [add_assoc]
    · rintro ⟨a,b,c,rfl⟩; simp [out3]

#print axioms xyz_regular
#print axioms xyz_residue
#print axioms ke_exact
#print axioms ko_exact
end HigherReconstruction.AbsoluteFixture.XZ
