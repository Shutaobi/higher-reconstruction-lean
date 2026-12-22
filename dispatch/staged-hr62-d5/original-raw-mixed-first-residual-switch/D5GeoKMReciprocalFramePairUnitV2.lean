import D5GeoKMAffineGraphReciprocalFrame

/-! In the f projective frame, inverting precisely the residual ratios
whose slots change between f and g is equivalent to inverting g's
original coefficient denominator. Ratios already switched in f are
units and are not additional coefficient requirements. -/
noncomputable section
open scoped BigOperators
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.ReciprocalFrame.PairAway

universe u v
variable {R : Type u} [CommRing R] {T : Type v} [CommRing T]

def changingSlots (f g : Fin 4 → Bool) : Finset (Fin 4) :=
  Finset.univ.filter (fun j => f j ≠ g j)

theorem mem_changingSlots (f g : Fin 4 → Bool) (j : Fin 4) :
    j ∈ changingSlots f g ↔ f j ≠ g j := by simp [changingSlots]

private theorem unit_left {a b : T} (h : IsUnit (a * b)) : IsUnit a := by
  obtain ⟨v, hv⟩ := h
  apply isUnit_of_mul_eq_one a (b * (↑v⁻¹ : T))
  calc
    _ = (↑v : T) * ↑v⁻¹ := by simp only [← mul_assoc, hv]
    _ = 1 := by simp

private theorem unit_prod_of {ι : Type*} (s : Finset ι) (a : ι → T)
    (h : ∀ j ∈ s, IsUnit (a j)) : IsUnit (∏ j ∈ s, a j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (isUnit_one : IsUnit (1 : T))
  | insert j s hj ih =>
    rw [Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).mul (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))

private theorem unit_factor {ι : Type*} (s : Finset ι) (a : ι → T)
    (h : IsUnit (∏ j ∈ s, a j)) (j : ι) (hj : j ∈ s) : IsUnit (a j) := by
  classical
  apply unit_left (b := ∏ k ∈ s.erase j, a k)
  rw [Finset.mul_prod_erase s a hj]
  exact h

private theorem coefficient_unit (x : Fin 4 → R) (g : Fin 4 → Bool) (φ : R →+* T)
    (h : ∀ j, g j = true → IsUnit (φ (x j))) :
    IsUnit (φ (flipDenominator x g)) := by
  classical
  change IsUnit (φ (∏ j : Fin 4, if g j = true then x j else 1))
  rw [map_prod]
  apply unit_prod_of
  intro j _
  by_cases hj : g j = true
  · rw [if_pos hj]
    exact h j hj
  · rw [if_neg hj, map_one]
    exact isUnit_one

private theorem coefficient_factor_unit (x : Fin 4 → R) (g : Fin 4 → Bool) (φ : R →+* T)
    (h : IsUnit (φ (flipDenominator x g))) (j : Fin 4) (hj : g j = true) :
    IsUnit (φ (x j)) := by
  obtain ⟨z, hz⟩ := flipDenominator_dvd x g j hj
  apply unit_left (b := φ z)
  simpa only [hz, map_mul] using h

variable (x : Fin 4 → R) (f g : Fin 4 → Bool)

def mark : FlipLocalization x f :=
  ∏ j ∈ changingSlots f g, localizedRead x f (MvPolynomial.X j)

theorem unit_mark_iff (φ : FlipLocalization x f →+* T) :
    IsUnit (φ (mark x f g)) ↔
      IsUnit (φ (algebraMap R (FlipLocalization x f) (flipDenominator x g))) := by
  classical
  let a : R →+* FlipLocalization x f := algebraMap R (FlipLocalization x f)
  change IsUnit (φ (mark x f g)) ↔ IsUnit ((φ.comp a) (flipDenominator x g))
  rw [mark, map_prod]
  constructor
  · intro h
    apply coefficient_unit x g (φ.comp a)
    intro j hg
    by_cases hf : f j = true
    · exact ((IsLocalization.Away.isUnit_of_dvd (S := FlipLocalization x f)
        (flipDenominator x f) (flipDenominator_dvd x f j hf)).map φ)
    · have hd : j ∈ changingSlots f g := (mem_changingSlots f g j).mpr (fun he => hf (he.trans hg))
      have hu := unit_factor (changingSlots f g) (fun k => φ (localizedRead x f (MvPolynomial.X k))) h j hd
      change IsUnit (φ (localizedRead x f (MvPolynomial.X j))) at hu
      rw [localizedRead_X_unflipped x f j hf] at hu
      exact hu
  · intro h
    apply unit_prod_of
    intro j hj
    by_cases hf : f j = true
    · exact (isUnit_of_mul_eq_one _ _ ((mul_comm _ _).trans (localizedRead_X_flipped_mul x f j hf))).map φ
    · have hff : f j = false := by
        cases h' : f j
        · rfl
        · exact (hf h').elim
      have hg : g j = true := by
        cases h' : g j
        · exact ((mem_changingSlots f g j).mp hj (hff.trans h'.symm)).elim
        · rfl
      rw [localizedRead_X_unflipped x f j hf]
      exact coefficient_factor_unit x g (φ.comp a) h j hg

#print axioms unit_mark_iff

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.ReciprocalFrame.PairAway
