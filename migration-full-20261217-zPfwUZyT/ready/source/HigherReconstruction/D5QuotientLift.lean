import HigherReconstruction.D5OrdinaryContactJets
import HigherReconstruction.D5OrdinaryAdic
import Mathlib.RingTheory.MvPowerSeries.Inverse

/-!
# Lifting coordinate images from the actual hypersurface quotient

The equations are the previously verified polynomials in the actual
formal variables, not approximated by abstract quotient generators.
This file treats coefficient-preserving algebra equivalences.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal
namespace QuotientLift

open V
open MvPowerSeries (X C constantCoeff)
open Singular (polys subAt ordinary)
variable {K : Type*} [Field K]
local notation "m" => ordinary K
local notation "𝕏" => (X x : S K)
local notation "𝕐" => (X y : S K)
local notation "ℤz" => (X z : S K)
set_option maxRecDepth 8192

def equationIdeal (f : S K) : Ideal (S K) := Ideal.span {f}
abbrev HypQuot (f : S K) := (S K) ⧸ equationIdeal f

def qmap (f : S K) : S K →ₐ[K] HypQuot f := Ideal.Quotient.mkₐ K _

theorem qmap_surj (f : S K) : Function.Surjective (qmap f) :=
  Ideal.Quotient.mkₐ_surjective K (equationIdeal f)

theorem qmap_eq_zero {f g : S K} : qmap f g = 0 ↔ g ∈ equationIdeal f :=
  Ideal.Quotient.eq_zero_iff_mem

@[simp] theorem qmap_self (f : S K) : qmap f f = 0 :=
  qmap_eq_zero.mpr (Ideal.mem_span_singleton_self _)

theorem equationIdeal_const {f : S K} (hf : constantCoeff f = 0)
    (g : S K) (hg : g ∈ equationIdeal f) : constantCoeff g = 0 := by
  obtain ⟨v,rfl⟩ := Ideal.mem_span_singleton'.mp hg
  rw [map_mul,hf,mul_zero]

def residue (f : S K) (hf : constantCoeff f = 0) : HypQuot f →+* K :=
  Ideal.Quotient.lift (equationIdeal f) constantCoeff (equationIdeal_const hf)

@[simp] theorem residue_qmap (f : S K) (hf : constantCoeff f = 0) (g : S K) :
    residue f hf (qmap f g) = constantCoeff g :=
  Ideal.Quotient.lift_mk _ _ _

theorem quotient_coord_not_unit (f : S K) (hf : constantCoeff f=0) (j : V) :
    ¬ IsUnit (qmap f (X j)) := by
  intro h
  have hc := h.map (residue f hf)
  have hz : IsUnit (0 : K) := by simpa only [residue_qmap,MvPowerSeries.constantCoeff_X] using hc
  exact hz.ne_zero rfl

/-- An actual K-algebra equivalence has actual lifts of all four images;
each lift has zero constant term, since it maps to a nonunit. -/
theorem lift_coords {f g : S K} (hf : constantCoeff f=0)
    (e : HypQuot f ≃ₐ[K] HypQuot g) :
    ∃ a : V → S K, (∀ j, constantCoeff (a j)=0) ∧
      ∀ j, qmap g (a j) = e (qmap f (X j)) := by
  choose a ha using fun j : V => qmap_surj g (e (qmap f (X j)))
  refine ⟨a,?_,ha⟩
  intro j
  by_contra hn
  have hunit : IsUnit (a j) := MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hn)
  have h := hunit.map (qmap g)
  rw [ha j] at h
  have hh := h.map e.symm.toAlgHom
  have hq : IsUnit (qmap f (X j)) := by simpa only [AlgEquiv.coe_algHom,AlgEquiv.symm_apply_apply] using hh
  exact quotient_coord_not_unit f hf j hq

theorem agree_on_polynomials {A : Type*} [CommSemiring A] [Algebra K A]
    (l r : S K →ₐ[K] A) (h : ∀ j : V, l (X j)=r (X j)) {f : S K} (hf : f ∈ polys K) :
    l f = r f := by
  induction hf using Algebra.adjoin_induction with
  | mem p hp => obtain ⟨j,rfl⟩ := hp; exact h j
  | algebraMap a => rw [AlgHom.commutes,AlgHom.commutes]
  | add f g _ _ hf hg => rw [map_add,map_add,hf,hg]
  | mul f g _ _ hf hg => rw [map_mul,map_mul,hf,hg]

/-- The actual substituted defining equation lies in the target
principal ideal. No topological extensionality of quotient maps
is needed since the input equation is polynomial. -/
theorem equation_membership {f g : S K} (fpoly : f ∈ polys K)
    (e : HypQuot f ≃ₐ[K] HypQuot g)
    (a : V → S K) (ha : ∀ j, constantCoeff (a j)=0)
    (hl : ∀ j, qmap g (a j) = e (qmap f (X j))) :
    subAt a ha f ∈ equationIdeal g := by
  apply qmap_eq_zero.mp
  let l := (qmap g).comp (subAt a ha)
  let r := e.toAlgHom.comp (qmap f)
  have hEq (j : V) : l (X j) = r (X j) := by
    change qmap g (subAt a ha (X j)) = e (qmap f (X j))
    rw [Singular.subAt_X]
    exact hl j
  have he := agree_on_polynomials l r hEq fpoly
  change qmap g (subAt a ha f) = e (qmap f f) at he
  rw [qmap_self,map_zero] at he
  exact he

theorem equation_multiple {f g : S K} (fpoly : f ∈ polys K)
    (e : HypQuot f ≃ₐ[K] HypQuot g)
    (a : V → S K) (ha : ∀ j, constantCoeff (a j)=0)
    (hl : ∀ j, qmap g (a j) = e (qmap f (X j))) :
    ∃ v : S K, v*g = subAt a ha f :=
  Ideal.mem_span_singleton'.mp (equation_membership fpoly e a ha hl)

theorem H_c_mod_three [CharZero K] (c : K) : (H_c c : S K) - 𝕏^2 ∈ m^3 := by
  have hh : (H_c c : S K)-𝕏^2 = (H_c c-(𝕏^2+𝕐*ℤz^2))+𝕐*ℤz^2 := by ring
  rw [hh]
  exact Ideal.add_mem _ (Ideal.pow_le_pow_right (I:=m) (by decide : 3≤4)
    (OrdinaryFamilyJet.family_mod_four c))
    (OrdinaryContactJets.cubic_mem (OrdinaryContactJets.coordinate_mem y)
      (OrdinaryContactJets.coordinate_mem z))

theorem H_c_in_m2 [CharZero K] (c : K) : (H_c c : S K) ∈ m^2 := by
  have h := Ideal.add_mem _ (Ideal.pow_le_pow_right (I:=m) (by decide : 2≤3)
    (H_c_mod_three c)) (Ideal.pow_mem_pow (OrdinaryContactJets.coordinate_mem x) 2)
  simpa only [sub_add_cancel] using h

theorem H_c_constant_zero [CharZero K] (c : K) : constantCoeff (H_c c : S K)=0 :=
  OrdinaryFamilyJet.const_zero_in_ordinary
    (by simpa only [pow_one] using Ideal.pow_le_pow_right (I:=m) (by decide : 1≤2) (H_c_in_m2 c))

/-- The actual quotient isomorphism produces actual substituted principal
multiples in both directions. Neither multiplier is asserted to be a unit
by this result alone. -/
theorem H_c_quotient_lifts [CharZero K] {c c' : K}
    (e : HypQuot (H_c c) ≃ₐ[K] HypQuot (H_c c')) :
    ∃ (a b : V → S K) (ha : ∀ j, constantCoeff (a j)=0) (hb : ∀ j, constantCoeff (b j)=0),
      (∀ j, qmap (H_c c') (a j) = e (qmap (H_c c) (X j))) ∧
      (∀ j, qmap (H_c c) (b j) = e.symm (qmap (H_c c') (X j))) ∧
      (∃ v, v*H_c c'=subAt a ha (H_c c)) ∧ (∃ w, w*H_c c=subAt b hb (H_c c')) := by
  obtain ⟨a,ha,al⟩ := lift_coords (H_c_constant_zero c) e
  obtain ⟨b,hb,bl⟩ := lift_coords (H_c_constant_zero c') e.symm
  exact ⟨a,b,ha,hb,al,bl,equation_multiple (Singular.H_c_mem c) e a ha al,
    equation_multiple (Singular.H_c_mem c') e.symm b hb bl⟩

end QuotientLift
end HigherReconstruction.D5Contact.Formal

