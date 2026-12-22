import HigherReconstruction.D5QuotientLift
import HigherReconstruction.D5OrdinaryProjection

/-!
# Actual inverse tangent substitutions and the principal multiplier

No inverse on the full power-series ring is postulated or asserted
here. The inverse identities are proved in S/m² by passing through the
actual hypersurface quotient, and suffice to prove the multiplier is a unit.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal
namespace QuotientTangent

open V QuotientLift
open MvPowerSeries (X C constantCoeff)
open Singular (subAt ordinary)
variable {K : Type*} [Field K]
local notation "m" => ordinary K
local notation "𝕏" => (X x : S K)
set_option maxRecDepth 8192

abbrev TangentJet (K : Type*) [Field K] := (S K) ⧸ (ordinary K)^2

def qjet : S K →ₐ[K] TangentJet K := Ideal.Quotient.mkₐ K _

theorem qjet_zero {f : S K} : qjet f=0 ↔ f ∈ m^2 :=
  Ideal.Quotient.eq_zero_iff_mem

def intoJet (f : S K) (hf : f ∈ m^2) : HypQuot f →ₐ[K] TangentJet K :=
  Ideal.Quotient.factorₐ K (show equationIdeal f ≤ m^2 by
    rw [equationIdeal,Ideal.span_singleton_le_iff_mem]; exact hf)

@[simp] theorem intoJet_qmap (f : S K) (hf : f ∈ m^2) (p : S K) :
    intoJet f hf (qmap f p) = qjet p := rfl

theorem const_of_m2 {f : S K} (hf : f ∈ m^2) : constantCoeff f=0 :=
  OrdinaryFamilyJet.const_zero_in_ordinary
    (by simpa only [pow_one] using Ideal.pow_le_pow_right (I:=m) (by decide : 1≤2) hf)

theorem nonunit_of_ordinary (f : S K) (hf0 : constantCoeff f=0)
    {p : S K} (hp : p ∈ m) : ¬ IsUnit (qmap f p) := by
  intro hu
  have hz := OrdinaryFamilyJet.const_zero_in_ordinary hp
  have h₀ : IsUnit (0 : K) := by simpa only [residue_qmap,hz] using hu.map (residue f hf0)
  exact h₀.ne_zero rfl

theorem equiv_lift_ordinary {f g : S K} (hf0 : constantCoeff f=0)
    (e : HypQuot f ≃ₐ[K] HypQuot g) {p : S K} (hp : p ∈ m) :
    ∃ v : S K, v ∈ m ∧ qmap g v = e (qmap f p) := by
  obtain ⟨v,hv⟩ := qmap_surj g (e (qmap f p))
  refine ⟨v,OrdinaryProjection.constant_ordinary ?_,hv⟩
  by_contra hn
  have hU : IsUnit v := MvPowerSeries.isUnit_iff_constantCoeff.mpr
    (isUnit_iff_ne_zero.mpr hn)
  have hq := hU.map (qmap g)
  rw [hv] at hq
  have hq' := hq.map e.symm.toAlgHom
  exact nonunit_of_ordinary f hf0 hp
    (by simpa only [AlgEquiv.coe_algHom,AlgEquiv.symm_apply_apply] using hq')

def throughQuotient {f g : S K} (e : HypQuot f ≃ₐ[K] HypQuot g)
    (hg : g ∈ m^2) : S K →ₐ[K] TangentJet K :=
  (intoJet g hg).comp (e.toAlgHom.comp (qmap f))

/-- Transport through a hypersurface equivalence descends to the common
first jet because each product of two original maximal ideal elements
lifts to a product of two target maximal ideal elements. -/
theorem throughQuotient_zero {f g : S K} (hf0 : constantCoeff f=0)
    (e : HypQuot f ≃ₐ[K] HypQuot g) (hg : g ∈ m^2)
    {p : S K} (hp : p ∈ m^2) : throughQuotient e hg p=0 := by
  rw [pow_two] at hp
  refine Submodule.mul_induction_on (C:=fun p : S K => throughQuotient e hg p=0) hp ?_ ?_
  · intro a ha b hb
    obtain ⟨a',ha',he⟩ := equiv_lift_ordinary hf0 e ha
    obtain ⟨b',hb',he'⟩ := equiv_lift_ordinary hf0 e hb
    have h : e (qmap f (a*b)) = qmap g (a'*b') := by
      simp only [map_mul,he,he']
    change intoJet g hg (e (qmap f (a*b))) = 0
    rw [h,intoJet_qmap]
    apply qjet_zero.mpr
    rw [pow_two]
    exact Ideal.mul_mem_mul ha' hb'
  · intro a b ha hb
    rw [map_add,ha,hb,add_zero]

theorem linearApprox_polynomial (p : S K) : OrdinaryProjection.linearApprox p ∈ Singular.polys K := by
  rw [OrdinaryProjection.linear_cast]
  let P := Singular.polys K
  have h (j : V) : C (OrdinaryProjection.linearCoefficient p j)*X j ∈ P :=
    P.mul_mem (Singular.scalar_mem _) (Singular.coord_mem _)
  exact P.add_mem (P.add_mem (P.add_mem (h t) (h y)) (h z)) (h x)

theorem quotient_tangent_agrees {f g : S K} (hf0 : constantCoeff f=0)
    (e : HypQuot f ≃ₐ[K] HypQuot g) (hg : g ∈ m^2)
    (a : V→S K) (ha : ∀ j, constantCoeff (a j)=0)
    (hl : ∀ j, qmap g (a j)=e (qmap f (X j)))
    {p : S K} (hp : constantCoeff p=0) :
    qjet (subAt a ha p) = throughQuotient e hg p := by
  let l := (qjet (K:=K)).comp (subAt a ha)
  let r := throughQuotient e hg
  have h (j : V) : l (X j)=r (X j) := by
    change qjet (subAt a ha (X j)) = intoJet g hg (e (qmap f (X j)))
    rw [Singular.subAt_X,← hl,intoJet_qmap]
  have hPoly := agree_on_polynomials l r h (linearApprox_polynomial p)
  have hm := OrdinaryProjection.linear_remainder hp
  have hl' : l p=l (OrdinaryProjection.linearApprox p) := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact qjet_zero.mpr (OrdinaryProjection.subAt_preserves a ha 2 hm)
  have hr' : r p=r (OrdinaryProjection.linearApprox p) := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact throughQuotient_zero hf0 e hg hm
  exact hl'.trans (hPoly.trans hr'.symm)

theorem inverse_tangent_one {f g : S K} (hf : f ∈ m^2) (hg : g ∈ m^2)
    (e : HypQuot f ≃ₐ[K] HypQuot g)
    (a b : V→S K) (ha : ∀ j, constantCoeff (a j)=0) (hb : ∀ j, constantCoeff (b j)=0)
    (al : ∀ j, qmap g (a j)=e (qmap f (X j)))
    (bl : ∀ j, qmap f (b j)=e.symm (qmap g (X j)))
    (j : V) : subAt b hb (subAt a ha (X j)) - X j ∈ m^2 := by
  rw [Singular.subAt_X]
  apply qjet_zero.mp
  rw [map_sub,sub_eq_zero,quotient_tangent_agrees (const_of_m2 hg) e.symm hf b hb bl (ha j)]
  change intoJet f hf (e.symm (qmap g (a j))) = qjet (X j)
  rw [al,AlgEquiv.symm_apply_apply,intoJet_qmap]

/-- The two actual choices of lifts are mutually inverse on m/m². -/
theorem inverse_tangent {f g : S K} (hf : f ∈ m^2) (hg : g ∈ m^2)
    (e : HypQuot f ≃ₐ[K] HypQuot g)
    (a b : V→S K) (ha : ∀ j, constantCoeff (a j)=0) (hb : ∀ j, constantCoeff (b j)=0)
    (al : ∀ j, qmap g (a j)=e (qmap f (X j)))
    (bl : ∀ j, qmap f (b j)=e.symm (qmap g (X j))) :
    (∀ j, subAt b hb (subAt a ha (X j))-X j ∈ m^2) ∧
    (∀ j, subAt a ha (subAt b hb (X j))-X j ∈ m^2) :=
  ⟨inverse_tangent_one hf hg e a b ha hb al bl,
   inverse_tangent_one hg hf e.symm b a hb ha bl al⟩

theorem variable_not_in_m2 (j : V) : (X j : S K) ∉ m^2 := by
  intro h
  have hₒ := OrdinaryFamilyJet.order_ordinary h
  have hz := MvPowerSeries.coeff_of_lt_order (f := (X j : S K)) (d := Finsupp.single j 1)
    (by simpa only [Finsupp.degree_single,Nat.cast_one] using
      (show (1:ℕ∞) < (X j : S K).order from lt_of_lt_of_le (by decide : (1:ℕ∞)<2) hₒ))
  simp only [MvPowerSeries.coeff_X,if_true,one_ne_zero] at hz

theorem image_order_one {a b : V→S K} {ha : ∀ j, constantCoeff (a j)=0}
    {hb : ∀ j, constantCoeff (b j)=0}
    (hinv : ∀ j, subAt b hb (subAt a ha (X j))-X j ∈ m^2) (j : V) :
    (subAt a ha (X j)).order=1 := by
  let p := subAt a ha (X j)
  have hp : constantCoeff p=0 := by
    change constantCoeff (subAt a ha (X j))=0
    rw [Singular.subAt_X]
    exact ha j
  have hp2 : p ∉ m^2 := by
    intro h
    change subAt a ha (X j) ∈ m^2 at h
    have hh := Ideal.sub_mem _ (OrdinaryProjection.subAt_preserves b hb 2 h) (hinv j)
    exact variable_not_in_m2 j (by simpa only [sub_sub_cancel] using hh)
  refine le_antisymm ?_ (Singular.order_one_le_of_const_zero p hp)
  apply le_of_not_gt
  intro h
  apply hp2
  apply OrdinaryFamilyJet.ordinary_order
  exact (ENat.add_one_le_iff (by decide : (1:ℕ∞)≠⊤)).mpr h

/-- The multiplier in the completed ring is a unit, not merely a
generator of the inverse-limit system of first jets. -/
theorem equation_multiplier_unit [CharZero K] {c c' : K}
    {a b : V→S K} {ha : ∀ j, constantCoeff (a j)=0}
    {hb : ∀ j, constantCoeff (b j)=0}
    (hinv : ∀ j, subAt b hb (subAt a ha (X j))-X j ∈ m^2)
    {v : S K} (hv : v*H_c c'=subAt a ha (H_c c)) : IsUnit v := by
  apply MvPowerSeries.isUnit_iff_constantCoeff.mpr
  apply isUnit_iff_ne_zero.mpr
  intro h0
  have hv1 := OrdinaryProjection.constant_ordinary h0
  have hProd := OrdinaryContactJets.mul_levels
    (OrdinaryContactJets.mem_one hv1) (H_c_in_m2 c')
  rw [hv] at hProd
  have hSq := OrdinaryProjection.subAt_preserves a ha 3 (H_c_mod_three c)
  rw [map_sub,map_pow] at hSq
  have hm : (subAt a ha 𝕏)^2 ∈ m^3 := by
    simpa only [sub_sub_cancel] using Ideal.sub_mem _ hProd hSq
  have hOrd := OrdinaryFamilyJet.order_ordinary hm
  rw [pow_two,MvPowerSeries.order_mul,image_order_one hinv] at hOrd
  norm_num at hOrd

end QuotientTangent
end HigherReconstruction.D5Contact.Formal

