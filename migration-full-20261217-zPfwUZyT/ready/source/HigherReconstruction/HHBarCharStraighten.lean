import HigherReconstruction.HHBarCharInverse

/-! Formal contact straightening. A logarithmic derivation with velocity
one in a selected direction makes the equation independent of that variable,
up to an explicit unit. Applying this to a syzygy proves the maximality test. -/
noncomputable section
namespace HigherReconstruction.Characteristic.Flow
open MvPowerSeries FormalSeriesPartial FormalCoordinateErasure FormalShiftDerivatives

variable {k I : Type*} [Field k] [CharZero k] [DecidableEq I] (j : I)
local notation "dx" => coordDeriv (R:=k) j

variable (V : Derivation k (MvPowerSeries I k) (MvPowerSeries I k))

theorem factor (f a : (MvPowerSeries I k)) (hf : V f = a * f) (y : (MvPowerSeries I k)) :
    hom j V (f*y) = erase {j} f * evolve j (fun z => V z + a*z) y := by
  refine unique j (fun z => hom j V (f*z))
      (fun z => erase {j} f * evolve j (fun z => V z + a*z) z) ?_ ?_ y
  · intro z
    rw [hom_erase,map_mul,map_mul,erase_evolve,erase_twice]
  · intro m h z
    have eq : V (f*z) = f * (V z + a*z) := by
      rw [V.leibniz,smul_eq_mul,smul_eq_mul,hf]
      ring
    rw [hom_D,eq,(dx).leibniz,derivative_erase,smul_zero,add_zero,smul_eq_mul,derivative_evolve]
    exact h (V z + a*z)

theorem straighten (hj : V (X j) = 1) (f a : (MvPowerSeries I k)) (hf : V f = a*f) :
    ∃ (e : (MvPowerSeries I k) ≃ₐ[k] (MvPowerSeries I k)) (u : (MvPowerSeries I k)), IsUnit u ∧ e f = u * erase {j} f := by
  refine ⟨coordinateChange j V hj,evolve j (fun z => V z + a*z) 1,?_,?_⟩
  · rw [isUnit_iff_constantCoeff,const_evolve,map_one]
    exact isUnit_one
  · change hom j V f = _ 
    simpa only [mul_one,mul_comm] using factor j V f a hf 1

variable [Fintype I]

def vector (v : I → (MvPowerSeries I k)) : Derivation k (MvPowerSeries I k) (MvPowerSeries I k) :=
  ∑ i, v i • coordDeriv (R:=k) i

omit [CharZero k] in
theorem vector_eval (v : I → (MvPowerSeries I k)) (f : (MvPowerSeries I k)) :
    vector v f = ∑ i, v i * coordDeriv (R:=k) i f := by
  unfold vector
  generalize (Finset.univ : Finset I) = t
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; rfl
  | @insert i t h ih =>
    rw [Finset.sum_insert h,Finset.sum_insert h,Derivation.add_apply,Derivation.smul_apply,
       smul_eq_mul,ih]

omit [CharZero k] in
theorem vector_X (v : I → (MvPowerSeries I k)) : vector v (X j) = v j := by
  rw [vector_eval]
  simp [coord_X]

theorem syzygy (f a : (MvPowerSeries I k)) (v : I → (MvPowerSeries I k))
    (rel : a*f + ∑ i, v i * coordDeriv (R:=k) i f = 0) (h : constantCoeff (v j) ≠ 0) :
    ∃ (e : (MvPowerSeries I k) ≃ₐ[k] (MvPowerSeries I k)) (u : (MvPowerSeries I k)), IsUnit u ∧ e f = u * erase {j} f := by
  obtain ⟨u,hu⟩ := (isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h) : IsUnit (v j))
  rw [← vector_eval] at rel
  refine straighten j ((↑u⁻¹ : (MvPowerSeries I k)) • vector v) ?_ f (↑u⁻¹ * (-a)) ?_
  · rw [Derivation.smul_apply,smul_eq_mul,vector_X,←hu,Units.inv_mul]
  · rw [Derivation.smul_apply,smul_eq_mul,eq_neg_of_add_eq_zero_right rel, mul_assoc,neg_mul]

/-- Maximality among all contact-equivalent equations, measured by
a set of coordinates the equation is independent of. -/
def Maximal (T : Finset I) (f : (MvPowerSeries I k)) : Prop :=
  erase T f = f ∧ ∀ (e : (MvPowerSeries I k) ≃ₐ[k] (MvPowerSeries I k)) (u g : (MvPowerSeries I k)) (U : Finset I),
    IsUnit u → e f = u*g → erase U g = g → U.card ≤ T.card

omit [CharZero k] [Fintype I] in
theorem erase_further {T : Finset I} {f : (MvPowerSeries I k)} (hf : erase T f = f) :
    erase (insert j T) (erase {j} f) = erase {j} f := by
  rw [erase_insert,erase_twice,erase,erase,rescale_rescale,mul_comm,←rescale_rescale]
  change erase {j} (erase T f) = erase {j} f
  rw [hf]

theorem maximality {T : Finset I} {f : (MvPowerSeries I k)} (hM : Maximal T f)
    (a : (MvPowerSeries I k)) (v : I → (MvPowerSeries I k)) (rel : a*f + ∑ i, v i * coordDeriv (R:=k) i f = 0)
    (hj : j ∉ T) : constantCoeff (v j) = 0 := by
  by_contra hn
  obtain ⟨e,u,hu,he⟩ := syzygy j f a v rel hn
  have b := hM.2 e u (erase {j} f) (insert j T) hu he (erase_further j hM.1)
  rw [Finset.card_insert_of_notMem hj] at b
  omega

#print axioms straighten
#print axioms maximality
end HigherReconstruction.Characteristic.Flow
