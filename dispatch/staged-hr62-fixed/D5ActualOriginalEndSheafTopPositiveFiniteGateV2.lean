import D5ActualOriginalEndSheafTopPositiveCoh

/-! With the original six opens there is no middle slot in degree
n+1 when n≥5. The remaining positive comparison only needs degrees
one through five, without applying a cohomology-vanishing theorem. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)

local instance : CommRing (chartRing (⊤ : (literalSixChartScheme K).Opens)) :=
  show CommRing ((literalSixChartScheme K).presheaf.obj
    (op (⊤ : (literalSixChartScheme K).Opens)) : Type u) from inferInstance

theorem nativeD5OriginalEndSheafTopPositiveCoh_subsingleton_ge_five (n : ℕ) (h : 5 ≤ n) :
    Subsingleton (nativeD5OriginalEndSheafTopPositiveCoh K T n) := by
  have mid : Subsingleton (NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤ (n + 1)) := by
    constructor
    intro f g
    funext s
    have bound := Finset.card_le_univ s.val
    have degree := s.property
    rw [Fintype.card_fin] at bound
    omega
  unfold nativeD5OriginalEndSheafTopPositiveCoh
  suffices hz : ∀ x : Coh (nativeD5OriginalEndSheafTopDifferential K T n)
      (nativeD5OriginalEndSheafTopDifferential K T (n + 1)), x = 0 from
    ⟨fun x y => (hz x).trans (hz y).symm⟩
  intro y
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
  have hx : x = 0 := Subtype.ext (mid.elim _ _)
  rw [hx]
  exact Submodule.zero_mem _

theorem nativeD5OriginalEndSheafTopPositiveCoh_iff_first_five :
    (∀ n : ℕ, Subsingleton (nativeD5OriginalEndSheafTopPositiveCoh K T n)) ↔
      (∀ j : Fin 5, Subsingleton (nativeD5OriginalEndSheafTopPositiveCoh K T (j : ℕ))) := by
  constructor
  · exact fun h j => h (j : ℕ)
  · intro h n
    by_cases hn : n < 5
    · exact h ⟨n, hn⟩
    · exact nativeD5OriginalEndSheafTopPositiveCoh_subsingleton_ge_five K T n (by omega)

#print axioms nativeD5OriginalEndSheafTopPositiveCoh_subsingleton_ge_five
#print axioms nativeD5OriginalEndSheafTopPositiveCoh_iff_first_five
end HigherReconstruction.D5ActualAffine
end
