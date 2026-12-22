import HigherReconstruction.D5OrdinaryDiagonal
import HigherReconstruction.D5OrdinaryContactJets
import HigherReconstruction.D5OrdinarySeparation

/-! The actual ordinary 22-jet contact obstruction for the H_c family.
The only substitutions entering the theorem are the zero-constant
coordinate functions and their genuine inverse on all four variables. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal
namespace OrdinaryContactFinal
open V Singular OrdinaryProjection OrdinaryLeading OrdinaryContactJets
open MvPowerSeries (X C constantCoeff)
variable {K : Type*} [Field K] [CharZero K]
local notation "m" => ordinary K

theorem diagonal_of_contact {u : S K} (hu : IsUnit u)
    (a b : V → S K) (ha : ∀ j, constantCoeff (a j)=0)
    (hb : ∀ j, constantCoeff (b j)=0)
    (inverse_right : ∀ j, subAt a ha (subAt b hb (X j)) = X j)
    {c c' : K} (he : u*subAt a ha (H_c c)-H_c c' ∈ m^23) :
    ∀ j, linearJet (subAt a ha) j j ≠ 0 := by
  let φ := subAt a ha
  have hφ : OrdinaryPreserving φ := by
    intro f hf
    have h : f ∈ m^1 := by simpa only [pow_one] using hf
    simpa only [pow_one] using subAt_preserves a ha 1 h
  have hκ : OrdinaryPreserving (killX (K:=K)) := by
    intro f hf
    have h : f ∈ m^1 := by simpa only [pow_one] using hf
    simpa only [pow_one] using killX_preserves 1 h
  have hl (j : V) : φ (X j) - linearApprox (φ (X j)) ∈ m^2 := by
    apply linear_remainder
    simpa only [φ,subAt_X] using ha j
  have hq := quadratic_contact_reduction hφ (unit_remainder u) (hl x) he
  have quad := quad_from_mem (constantCoeff u) (φ (X x)) hq
  obtain ⟨xt,xy,xz,_⟩ := square_constraints (unit_constant_ne_zero hu) quad
  have hxp : linearApprox (φ (X x)) = C (linearCoefficient (φ (X x)) x) * X x := by
    unfold linearApprox linearPoly
    rw [lin4_only_x xt xy xz,MvPolynomial.coe_mul,MvPolynomial.coe_C,MvPolynomial.coe_X]
  have hx : φ (X x) - C (linearCoefficient (φ (X x)) x) * X x ∈ m^2 := by
    rw [← hxp]
    exact hl x
  have hc := cubic_contact_reduction hφ hκ
    (by simp) (by simp) (by simp) (unit_remainder u) hx (hl y) (hl z) he
  have cubic := cubic_from_mem (constantCoeff u) (φ (X y)) (φ (X z)) hc
  exact diagonal_of_low_polynomials (unit_constant_ne_zero hu) a b ha hb inverse_right quad cubic

/-- Distinct parameters have non-contact-equivalent actual ordinary
22-jets. The error has order at least 23; no preservation of weights
or nonzero diagonal entries are required as separate inputs. -/
theorem distinguish_ordinary_22 {u : S K} (hu : IsUnit u)
    (a b : V → S K) (ha : ∀ j, constantCoeff (a j)=0)
    (hb : ∀ j, constantCoeff (b j)=0)
    (inverse_left : ∀ j, subAt b hb (subAt a ha (X j)) = X j)
    (inverse_right : ∀ j, subAt a ha (subAt b hb (X j)) = X j)
    {c c' : K} (he : u*subAt a ha (H_c c)-H_c c' ∈ m^23) : c = c' :=
  OrdinarySeparation.distinguish_of_diagonal hu a b ha hb inverse_left
    (diagonal_of_contact hu a b ha hb inverse_right he) he

end OrdinaryContactFinal
end HigherReconstruction.D5Contact.Formal
#print axioms HigherReconstruction.D5Contact.Formal.OrdinaryContactFinal.diagonal_of_contact
#print axioms HigherReconstruction.D5Contact.Formal.OrdinaryContactFinal.distinguish_ordinary_22
