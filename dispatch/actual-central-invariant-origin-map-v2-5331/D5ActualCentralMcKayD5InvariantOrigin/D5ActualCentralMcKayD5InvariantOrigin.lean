import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.Ring

/-! The literal binary-dihedral D5 invariant coordinates in the
ordinary (not relative-discriminant) central equation.  The same
coordinates give cofinal ideals for the completion upstairs. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.CentralMcKayD5

section
variable {R : Type*} [CommRing R]

def invariantX (a b half : R) : R := half * (a * b) * (a ^ 6 - b ^ 6)
def invariantY (a b i half : R) : R := i * half * (a ^ 6 + b ^ 6)
def invariantZ (a b : R) : R := (a * b) ^ 2

theorem invariantCoordinates_read_H₀ (a b i half : R)
    (hi : i ^ 2 = -1) (hh : 2 * half = 1) :
    invariantX a b half ^ 2 + invariantY a b i half ^ 2 * invariantZ a b +
      invariantZ a b ^ 4 = 0 := by
  have h₄ : (4 : R) * half ^ 2 = 1 := by
    calc
      _ = (2 * half) ^ 2 := by ring
      _ = 1 := by rw [hh, one_pow]
  calc
    _ = -((4 : R) * half ^ 2) * ((a * b) ^ 2) ^ 4 + ((a * b) ^ 2) ^ 4 := by
      simp only [invariantX, invariantY, invariantZ, mul_pow, hi]
      ring
    _ = 0 := by rw [h₄, neg_one_mul, neg_add_cancel]

theorem invariantOrigin_axes_pow_mem (a b i half : R)
    (hi : i ^ 2 = -1) (hh : 2 * half = 1) (I : Ideal R)
    (hy : invariantY a b i half ∈ I) (hz : invariantZ a b ∈ I) :
    a ^ 12 ∈ I ∧ b ^ 12 ∈ I := by
  have unit : (-(2 : R) * i) * (i * half) = 1 := by
    calc
      _ = -(2 * half) * i ^ 2 := by ring
      _ = 1 := by simp [hh, hi]
  have hy' : a ^ 6 + b ^ 6 ∈ I := by
    have hy'' := I.mul_mem_left (-(2 : R) * i) hy
    change (-(2 : R) * i) * ((i * half) * (a ^ 6 + b ^ 6)) ∈ I at hy''
    rw [← mul_assoc, unit, one_mul] at hy''
    exact hy''
  have hz' : ((a * b) ^ 2) ^ 3 ∈ I := by
    rw [pow_succ ((a * b) ^ 2) 2]
    exact I.mul_mem_left _ hz
  constructor
  · rw [show a ^ 12 = a ^ 6 * (a ^ 6 + b ^ 6) - ((a * b) ^ 2) ^ 3 by ring]
    exact I.sub_mem (I.mul_mem_left _ hy') hz'
  · rw [show b ^ 12 = b ^ 6 * (a ^ 6 + b ^ 6) - ((a * b) ^ 2) ^ 3 by ring]
    exact I.sub_mem (I.mul_mem_left _ hy') hz'

def invariantOriginIdeal (a b i half : R) : Ideal R :=
  Ideal.span ({invariantX a b half, invariantY a b i half, invariantZ a b} : Set R)

def axisOriginIdeal (a b : R) : Ideal R :=
  Ideal.span ({a} : Set R) ⊔ Ideal.span ({b} : Set R)

theorem axisOrigin_pow_le_invariantOrigin (a b i half : R)
    (hi : i ^ 2 = -1) (hh : 2 * half = 1) :
    axisOriginIdeal a b ^ 24 ≤ invariantOriginIdeal a b i half := by
  let I := invariantOriginIdeal a b i half
  have hy : invariantY a b i half ∈ I := Ideal.subset_span (by simp)
  have hz : invariantZ a b ∈ I := Ideal.subset_span (by simp)
  obtain ⟨ha, hb⟩ := invariantOrigin_axes_pow_mem a b i half hi hh I hy hz
  have ha' : Ideal.span ({a} : Set R) ^ 12 ≤ I := by
    rw [Ideal.span_singleton_pow]
    refine Ideal.span_le.mpr ?_
    intro x hx
    exact (Set.mem_singleton_iff.mp hx).symm ▸ ha
  have hb' : Ideal.span ({b} : Set R) ^ 12 ≤ I := by
    rw [Ideal.span_singleton_pow]
    refine Ideal.span_le.mpr ?_
    intro x hx
    exact (Set.mem_singleton_iff.mp hx).symm ▸ hb
  let A : Ideal R := Ideal.span ({a} : Set R)
  let B : Ideal R := Ideal.span ({b} : Set R)
  have hAB : (A ⊔ B) ^ (12 + 12 : ℕ) ≤ A ^ 12 ⊔ B ^ 12 :=
    Ideal.sup_pow_add_le_pow_sup_pow (I := A) (J := B)
  have hI : A ^ 12 ⊔ B ^ 12 ≤ I := sup_le ha' hb'
  change (A ⊔ B) ^ (12 + 12 : ℕ) ≤ I
  exact le_trans hAB hI

theorem invariantOrigin_le_axisOrigin (a b i half : R) :
    invariantOriginIdeal a b i half ≤ axisOriginIdeal a b := by
  let J := axisOriginIdeal a b
  have ha : a ∈ J := (show Ideal.span ({a} : Set R) ≤ J from le_sup_left)
    (Ideal.subset_span (Set.mem_singleton a))
  have hb : b ∈ J := (show Ideal.span ({b} : Set R) ≤ J from le_sup_right)
    (Ideal.subset_span (Set.mem_singleton b))
  have hab : a * b ∈ J := J.mul_mem_right _ ha
  have ha' : a ^ 6 ∈ J := (pow_succ a 5).symm ▸ J.mul_mem_left (a ^ 5) ha
  have hb' : b ^ 6 ∈ J := (pow_succ b 5).symm ▸ J.mul_mem_left (b ^ 5) hb
  apply Ideal.span_le.mpr
  intro z hz
  have h : z = invariantX a b half ∨ z = invariantY a b i half ∨ z = invariantZ a b := by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hz
  rcases h with rfl | rfl | rfl
  · exact J.mul_mem_right _ (J.mul_mem_left _ hab)
  · exact J.mul_mem_left _ (J.add_mem ha' hb')
  · rw [invariantZ, pow_two]
    exact J.mul_mem_left _ hab

#print axioms invariantCoordinates_read_H₀
#print axioms invariantOrigin_axes_pow_mem
#print axioms axisOrigin_pow_le_invariantOrigin
#print axioms invariantOrigin_le_axisOrigin
end
end HigherReconstruction.D5Contact.Formal.Geometry.CentralMcKayD5
