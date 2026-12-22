import HigherReconstruction.MoserJetCotangent
import Mathlib.LinearAlgebra.GeneralLinearGroup
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The actual linear coefficient matrix of a jet automorphism

The basis is the literal collection of one-letter words. The row i,
column j entry is the coefficient of i in the image of j. Bijectivity
of the whole substitution is equivalent to nonvanishing of this
determinant, not merely to an abstract inverse assumption.
-/

noncomputable section
namespace HigherReconstruction.Moser.InverseLimit

variable {k X : Type*} [Field k]

def firstWord (k : Type*) [Field k] (x : X) : FirstPiece k X :=
  ⟨word k [x], word_mem _ _ rfl⟩

def firstCoefficients (k X : Type*) [Field k] : (X →₀ k) →ₗ[k] FirstPiece k X :=
  Finsupp.linearCombination k (firstWord k)

theorem firstCoefficients_apply (c : X →₀ k) (i : X) :
    (firstCoefficients k X c).val [i] = c i := by
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero]; rfl
  | add p q hp hq =>
    rw [map_add]
    change (firstCoefficients k X p).val [i] + (firstCoefficients k X q).val [i] = p i + q i
    rw [hp, hq]
  | single j a =>
    rw [firstCoefficients, Finsupp.linearCombination_single]
    change (a • word k [j]) [i] = Finsupp.single j a i
    by_cases h : i = j
    · subst j
      simp [word]
    · rw [Finsupp.smul_apply, word, Finsupp.single_eq_of_ne (by simpa using h),
        Finsupp.single_eq_of_ne h, smul_zero]

private theorem firstCoefficients_cover (p : Poly k X) (hp : p ∈ homogeneous k (fun _ : X => 1) 1) :
    ∃ c : X →₀ k, (firstCoefficients k X c).val = p := by
  induction hp using Submodule.span_induction with
  | mem p h =>
    obtain ⟨u, hu, rfl⟩ := h
    have hl : u.length = 1 := (unitWeight u).symm.trans hu
    obtain ⟨x,rfl⟩ : ∃ x, u = [x] := by
      cases u with
      | nil => simp at hl
      | cons x u =>
        cases u with
        | nil => exact ⟨x,rfl⟩
        | cons y u => simp at hl
    exact ⟨Finsupp.single x 1, by simp [firstCoefficients, firstWord]⟩
  | zero => exact ⟨0, by rw [map_zero]; rfl⟩
  | add p q _ _ ep eq =>
    obtain ⟨a,ha⟩ := ep
    obtain ⟨b,hb⟩ := eq
    refine ⟨a+b, ?_⟩
    rw [map_add]
    change (firstCoefficients k X a).val + (firstCoefficients k X b).val = p+q
    rw [ha,hb]
  | smul a p _ ep =>
    obtain ⟨c,hc⟩ := ep
    refine ⟨a • c, ?_⟩
    rw [map_smul]
    change a • (firstCoefficients k X c).val = a • p
    rw [hc]

def firstCoeffEquiv (k X : Type*) [Field k] : (X →₀ k) ≃ₗ[k] FirstPiece k X :=
  LinearEquiv.ofBijective (firstCoefficients k X) ⟨by
    intro c d e
    apply Finsupp.ext
    intro i
    simpa only [firstCoefficients_apply] using congrArg (fun p : FirstPiece k X => p.val [i]) e,
    fun p => let ⟨c,e⟩ := firstCoefficients_cover p.val p.property
             ⟨c, Subtype.ext e⟩⟩

def firstBasis (k X : Type*) [Field k] : Module.Basis X k (FirstPiece k X) :=
  Module.Basis.ofRepr (firstCoeffEquiv k X).symm

theorem firstBasis_word (j : X) : firstBasis k X j = firstWord k j := by
  change firstCoefficients k X (Finsupp.single j 1) = _
  simp [firstCoefficients]

theorem firstBasis_coeff (p : FirstPiece k X) (i : X) :
    (firstBasis k X).repr p i = p.val [i] := by
  let c := (firstCoeffEquiv k X).symm p
  have e : firstCoefficients k X c = p := (firstCoeffEquiv k X).apply_symm_apply p
  rw [← e, firstCoefficients_apply]
  exact congrArg (fun z : X →₀ k => z i) ((firstCoeffEquiv k X).symm_apply_apply c)

section Matrix
variable [Fintype X] [DecidableEq X]

def linearMatrix {n : ℕ} (F : JetEndo k X n) (h : 2 ≤ n) : Matrix X X k :=
  LinearMap.toMatrixAlgEquiv (firstBasis k X) (F.cut h).firstPart

theorem linearMatrix_entry {n : ℕ} (F : JetEndo k X n) (h : 2 ≤ n) (i j : X) :
    linearMatrix F h i j = (F.assign j).val ⟨1, by omega⟩ [i] := by
  rw [linearMatrix, LinearMap.toMatrixAlgEquiv_apply, firstBasis_coeff, firstBasis_word]
  change ((F.cut h).run (trunc 2 (letter k j))).val 1 [i] = _
  have e := F.cut_natural h (trunc n (letter k j))
  rw [rest_trunc] at e
  rw [← e]
  rfl

theorem linearPart_det_iff {n : ℕ} (F : JetEndo k X n) (h : 2 ≤ n) :
    Function.Bijective F.run ↔ (linearMatrix F h).det ≠ 0 := by
  rw [F.bijective_iff_linearPart h]
  let E := LinearMap.toMatrixAlgEquiv (firstBasis k X)
  let f := (F.cut h).firstPart
  change Function.Bijective f ↔ (E f).det ≠ 0
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
  constructor
  · intro b
    let u := LinearMap.GeneralLinearGroup.ofLinearEquiv (LinearEquiv.ofBijective f b)
    have hU : IsUnit f := ⟨u,rfl⟩
    exact hU.map E
  · intro m
    obtain ⟨u, hu⟩ := m.map E.symm
    have he : (↑u : Module.End k (FirstPiece k X)) = f := hu.trans (E.symm_apply_apply f)
    rw [← he]
    exact (LinearMap.GeneralLinearGroup.toLinearEquiv u).bijective

end Matrix

#print axioms firstCoeffEquiv
#print axioms firstBasis_word
#print axioms firstBasis_coeff
#print axioms linearMatrix_entry
#print axioms linearPart_det_iff

end HigherReconstruction.Moser.InverseLimit

