import HigherReconstruction.FormalCoordinateErasure
import HigherReconstruction.DiagonalRegularCoefficients

/-!
# Actual regularity at every finite prefix of (1−s,z−y)

After 1−s, a prefix may be any finite subset of the original z−y
directions. Its kernel is computed using the actual formal coordinate
change and coordinate-erasure operators. A still-unselected coordinate
is nonzero-divisor modulo this ideal because its image is an actual
formal variable, whose regularity is checked directly by coefficients.
-/
namespace HigherReconstruction.CompletedDiagonalRegularity

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution FormalDiagonalCoordinates
open CompletedDiagonalFormal CompletedDiagonalSpecialization LaurentEvaluateOne
open FormalCoordinateErasure DiagonalRegularCoefficients

noncomputable section
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]

def active (T : Finset I) : Finset (I ⊕ I) := T.map ⟨Sum.inl, Sum.inl_injective⟩

omit [Fintype I] [DecidableEq I] in
@[simp] theorem active_mem (T : Finset I) (i : I) : Sum.inl i ∈ active T ↔ i ∈ T := by
  rw [active, Finset.mem_map]
  exact ⟨fun ⟨j, hj, e⟩ ↦ Sum.inl_injective e ▸ hj, fun h ↦ ⟨i, h, rfl⟩⟩

def pushHom : Coeff k I →ₐ[Periodic k] Coeff k I := substAlgHom push_ok
def backHom : Coeff k I →ₐ[Periodic k] Coeff k I := substAlgHom back_ok

omit [DecidableEq I] in
theorem back_pushHom (F : Coeff k I) : backHom (pushHom F) = F := by
  simp only [backHom, pushHom, substAlgHom_apply, back_push]

omit [Fintype I] [DecidableEq I] in
theorem base_none : baseAxis (k := k) (I := I) none = MvPowerSeries.C (axis k) := by
  simp only [baseAxis, ratio, axis, map_sub, map_one]

omit [DecidableEq I] in
theorem push_axis (i : I) : pushHom (baseAxis (k := k) (some i)) = X (Sum.inl i) := by
  change pushHom (X (Sum.inl i) - X (Sum.inr i)) = _
  simp only [pushHom, map_sub, substAlgHom_X, push, Sum.elim_inl, Sum.elim_inr,
    shift, z, y, add_sub_cancel_right]

def basePrefixIdeal (T : Finset I) : Ideal (Coeff k I) :=
  Ideal.span (insert (baseAxis none) ((fun i ↦ baseAxis (some i)) '' (↑T : Set I)))

def prefixIdeal (T : Finset I) : Ideal (S k I) :=
  Ideal.span (insert (aTuple none) ((fun i ↦ aTuple (some i)) '' (↑T : Set I)))

def basePrefixSpec (T : Finset I) : Coeff k I →+* PairSeries k I :=
  (evalSeries k).comp ((erase (active T)).comp pushHom.toRingHom)

def prefixSpec (T : Finset I) : S k I →+* Periodic (PairSeries k I) :=
  AddMonoidAlgebra.mapRangeRingHom ℤ (basePrefixSpec T)

@[simp] theorem basePrefix_none (T : Finset I) :
    basePrefixSpec T (baseAxis (k := k) none) = 0 := by
  change evalSeries k (erase (active T) (pushHom (baseAxis none))) = 0
  rw [base_none, show pushHom (I := I) (MvPowerSeries.C (axis k)) = MvPowerSeries.C (axis k)
    from pushHom.commutes (axis k), erase_C]
  exact (evalSeries_eq_zero_iff_mul k _).mpr ⟨1, (mul_one _).symm⟩

@[simp] theorem basePrefix_some (T : Finset I) (i : I) :
    basePrefixSpec T (baseAxis (k := k) (some i)) = if i ∈ T then 0 else X (Sum.inl i) := by
  change evalSeries k (erase (active T) (pushHom (baseAxis (some i)))) = _
  by_cases hi : i ∈ T <;> simp [push_axis, erase_X, active_mem, hi, evalSeries]

omit [DecidableEq I] in
theorem back_active_le (T : Finset I) :
    Ideal.map (backHom (k := k) (I := I)).toRingHom (coordinateIdeal (active T)) ≤
      basePrefixIdeal T := by
  rw [coordinateIdeal, Ideal.map_span]
  apply Ideal.span_le.mpr
  rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
  change backHom (X (Sum.inl i)) ∈ basePrefixIdeal T
  rw [backHom, substAlgHom_X]
  exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, hi, rfl⟩)

/-- The exact kernel at every finite subset of the given z−y coordinates,
with the independent Laurent ratio already specialized at 1. -/
theorem basePrefix_kernel (T : Finset I) :
    RingHom.ker (basePrefixSpec (k := k) T) = basePrefixIdeal T := by
  apply le_antisymm
  · intro F hF
    let G := pushHom F
    let H := erase (R := Periodic k) (active T) G
    have hH : evalSeries k H = 0 := hF
    obtain ⟨Q, hQ⟩ := (evalSeries_eq_zero_iff_mul k H).mp hH
    have hs : backHom (G - H) ∈ basePrefixIdeal T :=
      back_active_le T (Ideal.mem_map_of_mem backHom.toRingHom (erase_difference_mem _ _))
    have hp : backHom H = baseAxis (k := k) (I := I) none * backHom Q := by
      rw [hQ, map_mul, base_none]
      exact congrArg (fun x ↦ x * backHom Q) (backHom.commutes (axis k))
    have hn : backHom H ∈ basePrefixIdeal T := by
      rw [hp]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
    have ht := Ideal.add_mem _ hs hn
    rw [← map_add, sub_add_cancel] at ht
    change backHom (pushHom F) ∈ basePrefixIdeal T at ht
    rwa [back_pushHom] at ht
  · apply Ideal.span_le.mpr
    rintro x (rfl | ⟨i, hi, rfl⟩)
    · exact basePrefix_none T
    · change basePrefixSpec T (baseAxis (some i)) = 0
      rw [basePrefix_some, if_pos (show i ∈ T from hi)]

omit [Fintype I] [DecidableEq I] in
theorem map_prefixIdeal (T : Finset I) :
    Ideal.map (constant (R := Coeff k I)) (basePrefixIdeal T) = prefixIdeal T := by
  change Ideal.map (put (k := k) (I := I)) (basePrefixIdeal T) = _
  rw [basePrefixIdeal, prefixIdeal, Ideal.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    rcases hq with rfl | ⟨i, hi, rfl⟩
    · rw [← axis_actual]
      exact Set.mem_insert _ _
    · rw [← axis_actual]
      exact Set.mem_insert_of_mem _ ⟨i, hi, rfl⟩
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact ⟨baseAxis none, Set.mem_insert _ _, (axis_actual none).symm⟩
    · exact ⟨baseAxis (some i), Set.mem_insert_of_mem _ ⟨i, hi, rfl⟩,
        (axis_actual (some i)).symm⟩

theorem prefix_kernel (T : Finset I) :
    RingHom.ker (prefixSpec (k := k) T) = prefixIdeal T := by
  rw [prefixSpec, laurent_kernel, basePrefix_kernel, map_prefixIdeal]

omit [DecidableEq I] in
theorem prefixIdeal_univ :
    prefixIdeal (k := k) (Finset.univ : Finset I) = diagonalIdeal := by
  rw [prefixIdeal, diagonalIdeal]
  congr 1
  ext r
  constructor
  · rintro (rfl | ⟨i, _, rfl⟩)
    · exact ⟨none, rfl⟩
    · exact ⟨some i, rfl⟩
  · rintro ⟨i, rfl⟩
    cases i with
    | none => exact Set.mem_insert _ _
    | some i => exact Set.mem_insert_of_mem _ ⟨i, Finset.mem_univ i, rfl⟩

theorem prefix_axis_image (T : Finset I) (i : I) (hi : i ∉ T) :
    prefixSpec T (aTuple (k := k) (some i)) =
      AddMonoidAlgebra.single 0 (X (Sum.inl i)) := by
  rw [axis_actual]
  change AddMonoidAlgebra.mapRangeRingHom ℤ (basePrefixSpec T)
    (AddMonoidAlgebra.single 0 (baseAxis (some i))) = _
  rw [AddMonoidAlgebra.mapRangeRingHom_single, basePrefix_some, if_neg hi]

/-- The next entry is a nonzerodivisor after taking exactly the previous
literal diagonal entries. No abstract regularity input is used. -/
theorem next_axis_regular (T : Finset I) (i : I) (hi : i ∉ T) (F : S k I)
    (h : aTuple (some i) * F ∈ prefixIdeal T) : F ∈ prefixIdeal T := by
  rw [← prefix_kernel] at h ⊢
  change prefixSpec T (aTuple (some i) * F) = 0 at h
  change prefixSpec T F = 0
  rw [map_mul, prefix_axis_image T i hi] at h
  exact laurent_const_regular _ (fun G hG ↦ coordinate_regular _ G hG) _ h

theorem prefix_multiplication_injective (T : Finset I) (i : I) (hi : i ∉ T) :
    Function.Injective fun F : S k I ⧸ prefixIdeal T ↦
      Ideal.Quotient.mk _ (aTuple (some i)) * F := by
  intro F G h
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective F
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective G
  change Ideal.Quotient.mk (prefixIdeal T) (aTuple (some i)) * Ideal.Quotient.mk _ f =
    Ideal.Quotient.mk (prefixIdeal T) (aTuple (some i)) * Ideal.Quotient.mk _ g at h
  rw [← map_mul, ← map_mul] at h
  have he := (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp h
  rw [← mul_sub] at he
  exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr (next_axis_regular T i hi _ he)

theorem prefix_proper (T : Finset I) : prefixIdeal (k := k) T ≠ ⊤ := by
  intro h
  have h1 : (1 : S k I) ∈ prefixIdeal T := by rw [h]; trivial
  rw [← prefix_kernel] at h1
  change prefixSpec T (1 : S k I) = 0 at h1
  rw [map_one] at h1
  exact one_ne_zero h1

#print axioms basePrefix_kernel
#print axioms prefix_kernel
#print axioms next_axis_regular
#print axioms prefix_multiplication_injective
#print axioms prefix_proper
#print axioms prefixIdeal_univ

end

end HigherReconstruction.CompletedDiagonalRegularity

