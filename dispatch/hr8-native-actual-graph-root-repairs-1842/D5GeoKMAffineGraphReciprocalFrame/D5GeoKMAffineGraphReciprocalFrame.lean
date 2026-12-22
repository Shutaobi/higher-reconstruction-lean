import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.Away.Basic

/-! The closure of the same dense affine graph in a different projective
frame is the principal localization of its regular chart at the product
of exactly the flipped coordinates. This keeps the actual scalar and
ratio maps, not just the abstract isomorphism type of the cut. -/
noncomputable section
open scoped BigOperators
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.ReciprocalFrame
universe u v

variable {R : Type u} [CommRing R] {S : Type v} [CommRing S]

private def selected {A : Type*} [One A] (x : Fin 4 → A) (flip : Fin 4 → Bool) (j : Fin 4) : A :=
  if flip j = true then x j else 1

def flipDenominator (x : Fin 4 → R) (flip : Fin 4 → Bool) : R :=
  ∏ j, selected x flip j

abbrev FlipLocalization (x : Fin 4 → R) (flip : Fin 4 → Bool) :=
  Localization.Away (flipDenominator x flip)

private def inversePolynomial (flip : Fin 4 → Bool) : MvPolynomial (Fin 4) R :=
  ∏ j, selected MvPolynomial.X flip j

theorem flipDenominator_dvd (x : Fin 4 → R) (flip : Fin 4 → Bool) (j : Fin 4)
    (hj : flip j = true) : x j ∣ flipDenominator x flip := by
  classical
  refine ⟨∏ k ∈ (Finset.univ : Finset (Fin 4)).erase j, selected x flip k, ?_⟩
  have h := Finset.mul_prod_erase (Finset.univ : Finset (Fin 4)) (selected x flip)
    (Finset.mem_univ j)
  rw [selected, if_pos hj] at h
  exact h.symm

variable (x : Fin 4 → R) (flip : Fin 4 → Bool)

/-- A factor is inverted only when its original projective frame is
switched. The unswitched generator is the literal original ratio. -/
private theorem localGenerator_unit (j : Fin 4) (hj : flip j = true) :
    IsUnit (algebraMap R (FlipLocalization x flip) (x j)) :=
  IsLocalization.Away.isUnit_of_dvd (S := FlipLocalization x flip)
    (flipDenominator x flip) (flipDenominator_dvd x flip j hj)

private def localizedVar (j : Fin 4) : FlipLocalization x flip :=
  if hj : flip j = true then ↑(localGenerator_unit x flip j hj).unit⁻¹
  else algebraMap R (FlipLocalization x flip) (x j)

def localizedRead : MvPolynomial (Fin 4) R →+* FlipLocalization x flip :=
  MvPolynomial.eval₂Hom (algebraMap R (FlipLocalization x flip)) (localizedVar x flip)

theorem localizedRead_C (a : R) :
    localizedRead x flip (MvPolynomial.C a) = algebraMap R (FlipLocalization x flip) a :=
  MvPolynomial.eval₂Hom_C _ _ _

private theorem localizedRead_X (j : Fin 4) :
    localizedRead x flip (MvPolynomial.X j) = localizedVar x flip j :=
  MvPolynomial.eval₂Hom_X' _ _ _

private theorem mul_unit_inverse {A : Type*} [CommRing A] {a : A} (ha : IsUnit a) :
    a * (↑ha.unit⁻¹ : A) = 1 := by
  calc
    _ = (↑ha.unit : A) * ↑ha.unit⁻¹ :=
      congrArg (fun t : A => t * (↑ha.unit⁻¹ : A)) ha.unit_spec.symm
    _ = 1 := by simp

private theorem localGenerator_mul_var (j : Fin 4) (hj : flip j = true) :
    algebraMap R (FlipLocalization x flip) (x j) * localizedVar x flip j = 1 := by
  rw [localizedVar, dif_pos hj]
  exact mul_unit_inverse (localGenerator_unit x flip j hj)

theorem localizedRead_X_unflipped (j : Fin 4) (hj : flip j ≠ true) :
    localizedRead x flip (MvPolynomial.X j) = algebraMap R (FlipLocalization x flip) (x j) := by
  rw [localizedRead_X, localizedVar, dif_neg hj]

theorem localizedRead_X_flipped_mul (j : Fin 4) (hj : flip j = true) :
    algebraMap R (FlipLocalization x flip) (x j) * localizedRead x flip (MvPolynomial.X j) = 1 := by
  rw [localizedRead_X]
  exact localGenerator_mul_var x flip j hj

private theorem evalDen_mul_inversePolynomial {T : Type*} [CommRing T] (ρ : R →+* T)
    (v : Fin 4 → T) (hv : ∀ j, flip j = true → ρ (x j) * v j = 1) :
    ρ (flipDenominator x flip) * MvPolynomial.eval₂Hom ρ v (inversePolynomial flip) = 1 := by
  classical
  rw [flipDenominator, inversePolynomial, map_prod, map_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro j _
  by_cases hj : flip j = true
  · simpa only [selected, if_pos hj, MvPolynomial.eval₂Hom_X'] using hv j hj
  · simp only [selected, if_neg hj, map_one, one_mul]

theorem localizedRead_surjective : Function.Surjective (localizedRead x flip) := by
  intro z
  let d := flipDenominator x flip
  let a₀ := algebraMap R (FlipLocalization x flip) d
  let q := inversePolynomial (R := R) flip
  let b := localizedRead x flip q
  have hb : a₀ * b = 1 :=
    evalDen_mul_inversePolynomial x flip _ _ (localGenerator_mul_var x flip)
  obtain ⟨n, c, hc⟩ := IsLocalization.Away.surj (S := FlipLocalization x flip) d z
  have hc' : z * a₀ ^ n = algebraMap R (FlipLocalization x flip) c := hc
  have hu : IsUnit (a₀ ^ n) :=
    IsLocalization.Away.algebraMap_pow_isUnit (S := FlipLocalization x flip) d n
  have hp : (a₀ * b) ^ n = (1 : FlipLocalization x flip) ^ n :=
    congrArg (fun a : FlipLocalization x flip => a ^ n) hb
  rw [mul_pow, one_pow] at hp
  have hreverse : b ^ n * a₀ ^ n = 1 := (mul_comm _ _).trans hp
  refine ⟨MvPolynomial.C c * q ^ n, hu.mul_right_cancel ?_⟩
  rw [map_mul, map_pow, localizedRead_C]
  change (algebraMap R (FlipLocalization x flip) c * b ^ n) * a₀ ^ n = z * a₀ ^ n
  rw [mul_assoc, hreverse, mul_one, hc']

variable (ρ : R →+* S) (hu : ∀ j, IsUnit (ρ (x j)))

private def denseVar (j : Fin 4) : S :=
  if flip j = true then ↑(hu j).unit⁻¹ else ρ (x j)

def denseRead : MvPolynomial (Fin 4) R →+* S :=
  MvPolynomial.eval₂Hom ρ (denseVar x flip ρ hu)

private theorem denseRead_C (a : R) :
    denseRead x flip ρ hu (MvPolynomial.C a) = ρ a :=
  MvPolynomial.eval₂Hom_C _ _ _

private theorem denseRead_X (j : Fin 4) :
    denseRead x flip ρ hu (MvPolynomial.X j) = denseVar x flip ρ hu j :=
  MvPolynomial.eval₂Hom_X' _ _ _

private theorem denseGenerator_mul_var (j : Fin 4) (hj : flip j = true) :
    ρ (x j) * denseVar x flip ρ hu j = 1 := by
  rw [denseVar, if_pos hj]
  exact mul_unit_inverse (hu j)

include hu in
private theorem denseDen_isUnit : IsUnit (ρ (flipDenominator x flip)) :=
  isUnit_of_mul_eq_one _ _ (evalDen_mul_inversePolynomial x flip ρ
    (denseVar x flip ρ hu) (denseGenerator_mul_var x flip ρ hu))

private def localToDense : FlipLocalization x flip →+* S :=
  IsLocalization.Away.lift (S := FlipLocalization x flip) (g := ρ) (flipDenominator x flip)
    (denseDen_isUnit x flip ρ hu)

private theorem localToDense_base (a : R) :
    localToDense x flip ρ hu (algebraMap R (FlipLocalization x flip) a) = ρ a :=
  IsLocalization.Away.lift_eq (S := FlipLocalization x flip) (g := ρ) (flipDenominator x flip)
    (denseDen_isUnit x flip ρ hu) a

theorem denseRead_factor :
    (localToDense x flip ρ hu).comp (localizedRead x flip) = denseRead x flip ρ hu := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change localToDense x flip ρ hu (localizedRead x flip (MvPolynomial.C a)) =
      denseRead x flip ρ hu (MvPolynomial.C a)
    rw [localizedRead_C, localToDense_base, denseRead_C]
  · intro j
    change localToDense x flip ρ hu (localizedRead x flip (MvPolynomial.X j)) =
      denseRead x flip ρ hu (MvPolynomial.X j)
    rw [localizedRead_X, denseRead_X]
    by_cases hj : flip j = true
    · apply (hu j).mul_left_cancel
      have h := congrArg (localToDense x flip ρ hu) (localGenerator_mul_var x flip j hj)
      change localToDense x flip ρ hu
        (algebraMap R (FlipLocalization x flip) (x j) * localizedVar x flip j) =
          localToDense x flip ρ hu 1 at h
      rw [map_mul, localToDense_base, map_one] at h
      exact h.trans (denseGenerator_mul_var x flip ρ hu j hj).symm
    · rw [localizedVar, dif_neg hj, denseVar, if_neg hj, localToDense_base]

theorem denseRead_kernel (hρ : Function.Injective ρ) :
    RingHom.ker (denseRead x flip ρ hu) = RingHom.ker (localizedRead x flip) := by
  let f := localToDense x flip ρ hu
  have hinj : Function.Injective f := by
    refine (IsLocalization.injective_iff_map_algebraMap_eq
      (Submonoid.powers (flipDenominator x flip)) f).mpr ?_
    intro a b
    constructor
    · exact congrArg f
    · intro h
      change localToDense x flip ρ hu (algebraMap R (FlipLocalization x flip) a) =
        localToDense x flip ρ hu (algebraMap R (FlipLocalization x flip) b) at h
      rw [localToDense_base, localToDense_base] at h
      exact congrArg (algebraMap R (FlipLocalization x flip)) (hρ h)
  rw [← denseRead_factor x flip ρ hu]
  refine le_antisymm ?_ ?_
  · intro a ha
    apply RingHom.mem_ker.mpr
    apply hinj
    rw [map_zero]
    exact RingHom.mem_ker.mp ha
  · intro a ha
    apply RingHom.mem_ker.mpr
    change f (localizedRead x flip a) = 0
    rw [RingHom.mem_ker.mp ha, map_zero]

def closureRingEquiv (hρ : Function.Injective ρ) :
    MvPolynomial (Fin 4) R ⧸ RingHom.ker (denseRead x flip ρ hu) ≃+* FlipLocalization x flip :=
  (Ideal.quotEquivOfEq (denseRead_kernel x flip ρ hu hρ)).trans
    ((localizedRead x flip).quotientKerEquivOfSurjective (localizedRead_surjective x flip))

theorem closureRingEquiv_mk (hρ : Function.Injective ρ) (a : MvPolynomial (Fin 4) R) :
    closureRingEquiv x flip ρ hu hρ (Ideal.Quotient.mk (RingHom.ker (denseRead x flip ρ hu)) a) =
      localizedRead x flip a := by
  rw [closureRingEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]

/-- Pulling the actual polynomial graph arrow back to the alternate
frame still sends every original scalar through the prescribed map. -/
theorem closureRingEquiv_C (hρ : Function.Injective ρ) (a : R) :
    closureRingEquiv x flip ρ hu hρ (Ideal.Quotient.mk (RingHom.ker (denseRead x flip ρ hu))
      (MvPolynomial.C a)) = algebraMap R (FlipLocalization x flip) a := by
  rw [closureRingEquiv_mk, localizedRead_C]

#print axioms flipDenominator_dvd
#print axioms localizedRead_X_unflipped
#print axioms localizedRead_X_flipped_mul
#print axioms localizedRead_surjective
#print axioms denseRead_factor
#print axioms denseRead_kernel
#print axioms closureRingEquiv_mk
#print axioms closureRingEquiv_C

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.ReciprocalFrame
