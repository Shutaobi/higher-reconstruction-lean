import D5ActualOriginalCechWindowAnchor
import HigherReconstruction.D5GeoCechRestrictions

/-! The distinguished anchor deletion in the actual ordered Čech row:
when a is absent from s, deleting a from insert a s gives s. The
actual same-T restriction followed by anchor transport is the identity,
and its two literal ordered signs cancel to +1. This is one local
summand only, not a global acyclicity or resolution assertion. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

theorem nativeActualCechSign_insert_anchor {m : ℕ} (s : Finset (Fin m)) (a : Fin m) :
    sign (insert a s) a = (-1 : ℤ) ^ (s.filter fun b => b < a).card := by
  simp [sign, Finset.filter_insert]

theorem nativeActualCechSign_mul_self {m : ℕ} (s : Finset (Fin m)) (a : Fin m) :
    sign s a * sign s a = 1 := by
  unfold sign
  rw [← mul_pow]
  have one : (-1 : ℤ) * (-1) = 1 := by decide
  rw [one, one_pow]

variable (K : Type u) [Field K] [CharZero K]

theorem nativeD5OriginalCechWindow_anchor_diagonalSummand
    (T : (literalSixChartScheme K).Modules) (V : (literalSixChartScheme K).Opens)
    (a : Fin 6) (h : V ≤ nativeD5OriginalSixOrderedAtlas K a)
    (s : Finset (Fin 6)) (ha : a ∉ s)
    (x : chartSections (nativeD5OriginalCechWindow K V s) T) :
    (insert a s).erase a = s ∧
      let S := insert a s
      let e := nativeD5OriginalCechWindow_anchor_open K V a h s
      let F := T.val.presheaf
      sign S a • (F.map (eqToHom e.symm).op
        (sign S a • F.map (nativeD5OriginalCechWindow_restriction K V (Finset.subset_insert a s)).op x)) = x := by
  refine ⟨?_, ?_⟩
  · ext i
    by_cases hi : i = a
    · subst i
      simp [ha]
    · simp [Finset.mem_erase, hi]
  · let S := insert a s
    let A := nativeD5OriginalCechWindow K V s
    let A' := nativeD5OriginalCechWindow K V S
    let e : A' = A := nativeD5OriginalCechWindow_anchor_open K V a h s
    let F := T.val.presheaf
    let r : op A ⟶ op A' := (nativeD5OriginalCechWindow_restriction K V (Finset.subset_insert a s)).op
    let p : op A' ⟶ op A := (eqToHom e.symm).op
    have same : r ≫ p = 𝟙 (op A) := Subsingleton.elim _ _
    have composite : F.map r ≫ F.map p = 𝟙 (F.obj (op A)) := by
      rw [← F.map_comp, same, F.map_id]
    have read : F.map p (F.map r x) = x :=
      congrArg (fun f : F.obj (op A) ⟶ F.obj (op A) => f x) composite
    change sign S a • F.map p (sign S a • F.map r x) = x
    rw [map_zsmul, smul_smul, nativeActualCechSign_mul_self, one_smul, read]

#print axioms nativeActualCechSign_insert_anchor
#print axioms nativeActualCechSign_mul_self
#print axioms nativeD5OriginalCechWindow_anchor_diagonalSummand
end HigherReconstruction.D5ActualAffine
end
