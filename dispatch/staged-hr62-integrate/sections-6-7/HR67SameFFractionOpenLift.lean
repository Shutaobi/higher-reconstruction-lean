import HigherReconstruction.HR67SameFGenericSectionRead
import Mathlib.AlgebraicGeometry.Restrict

/-! The literal fraction morphism of the original affine target lands
in every nonempty open of that target. A nonempty principal subopen
contains its entire range: the corresponding nonzero element becomes
a unit in the original fraction field. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
universe u

variable {R : CommRingCat.{u}} [IsDomain R]

theorem nativeSameFFractionPoint_mem_basicOpen (q : Spec (NativeSameFFractionRing R))
    (r : R) (ne : r ≠ 0) :
    (Spec.map (nativeSameFFractionMap R)).base q ∈ PrimeSpectrum.basicOpen r := by
  apply (PrimeSpectrum.mem_basicOpen r _).mpr
  let z : FractionRing (R : Type u) := algebraMap (R : Type u) (FractionRing (R : Type u)) r
  have nz : z ≠ 0 := by
    intro hz
    exact ne ((IsFractionRing.injective (R : Type u) (FractionRing (R : Type u)))
      (hz.trans (map_zero _).symm))
  change z ∉ q.asIdeal
  intro hmem
  have h₁ : (1 : FractionRing (R : Type u)) ∈ q.asIdeal := by
    simpa only [inv_mul_cancel₀ nz] using q.asIdeal.mul_mem_left z⁻¹ hmem
  apply q.isPrime.ne_top
  apply le_antisymm le_top
  intro x _
  simpa only [mul_one] using q.asIdeal.mul_mem_left x h₁

theorem nativeSameFFractionRange_in_open (W : (Spec R).Opens) (h : Set.Nonempty W.1) :
    Set.range (Spec.map (nativeSameFFractionMap R)).base ⊆ W.1 := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨_, ⟨r, rfl⟩, hr, hsub⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := (R : Type u))).isOpen_iff.mp W.isOpen x hx
  have nz : r ≠ 0 := by
    intro hz
    apply (PrimeSpectrum.mem_basicOpen r x).mp hr
    rw [hz]
    exact x.asIdeal.zero_mem
  rintro _ ⟨q, rfl⟩
  exact hsub (nativeSameFFractionPoint_mem_basicOpen q r nz)

def nativeSameFFractionLiftToOpen (W : (Spec R).Opens) (h : Set.Nonempty W.1) :
    Spec (NativeSameFFractionRing R) ⟶ (W : Scheme) :=
  IsOpenImmersion.lift W.ι (Spec.map (nativeSameFFractionMap R)) (by
    rw [Scheme.Opens.range_ι]
    exact nativeSameFFractionRange_in_open W h)

theorem nativeSameFFractionLiftToOpen_over (W : (Spec R).Opens) (h : Set.Nonempty W.1) :
    nativeSameFFractionLiftToOpen W h ≫ W.ι = Spec.map (nativeSameFFractionMap R) :=
  IsOpenImmersion.lift_fac _ _ _

#print axioms nativeSameFFractionPoint_mem_basicOpen
#print axioms nativeSameFFractionRange_in_open
#print axioms nativeSameFFractionLiftToOpen_over
end HigherReconstruction.D5ActualAffine
end
