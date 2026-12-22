import HigherReconstruction.HR42BoothFiniteBarSupport
import Mathlib.LinearAlgebra.Finsupp.Supported

/-! A closed set of actual bar coordinates gives an honest
restricted differential on the supported terms, with split transition
inclusions. The lowest bar term maps into the retained Ae later. -/
noncomputable section
namespace HigherReconstruction.PCTensor.Words

universe u
variable (R : Type u) [CommRing R] {I : ℕ → Type u} [DecidableEq (Sigma I)]

def boothStageCells (s : Finset (Sigma I)) (n : ℕ) : Set (I n) :=
  {i | ⟨n,i⟩ ∈ s}

abbrev boothStageTerm (s : Finset (Sigma I)) (n : ℕ) :=
  Finsupp.supported R R (boothStageCells s n)

variable (D : ∀ n, (I (n+1) →₀ R) →ₗ[R] (I n →₀ R))

def boothStageDrows (n : ℕ) (i : I (n+1)) : I n →₀ R :=
  D n (Finsupp.single i 1)

theorem boothStageD_le (s : Finset (Sigma I))
    (hs : ∀ a ∈ s, boothBarParents (boothStageDrows R D) a ⊆ s) (n : ℕ) :
    boothStageTerm R s (n+1) ≤ (boothStageTerm R s n).comap (D n) := by
  classical
  change Finsupp.supported R R (boothStageCells s (n+1)) ≤
    (Finsupp.supported R R (boothStageCells s n)).comap (D n)
  rw [Finsupp.supported_eq_span_single]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, hi, rfl⟩
  change ((D n (Finsupp.single i 1)).support : Set (I n)) ⊆ boothStageCells s n
  intro j hj
  change (⟨n,j⟩ : Sigma I) ∈ s
  apply hs ⟨n+1,i⟩ hi
  change (⟨n,j⟩ : Sigma I) ∈ (boothStageDrows R D n i).support.image (Sigma.mk n)
  exact Finset.mem_image.mpr ⟨j,hj,rfl⟩

abbrev boothStageClosed (s : Finset (Sigma I)) :=
  boothBarFiniteStage (boothStageDrows R D) s

def boothStageRestrictedD (s : Finset (Sigma I)) (n : ℕ) :
    boothStageTerm R (boothStageClosed R D s) (n+1) →ₗ[R]
      boothStageTerm R (boothStageClosed R D s) n :=
  ((D n).comp (boothStageTerm R (boothStageClosed R D s) (n+1)).subtype).codRestrict _
    (fun x => boothStageD_le R D _ (boothBarFiniteStage_closed _ s) n x.property)

theorem boothStageRestrictedD_val (s : Finset (Sigma I)) (n : ℕ)
    (x : boothStageTerm R (boothStageClosed R D s) (n+1)) :
    (boothStageRestrictedD R D s n x).val = D n x.val := rfl

section Transition
variable {s t : Finset (Sigma I)}

def boothStageInclusion (h : s ⊆ t) (n : ℕ) :
    boothStageTerm R s n →ₗ[R] boothStageTerm R t n :=
  Submodule.inclusion (Finsupp.supported_mono (fun _ hi => h hi))

def boothStageRetraction (n : ℕ) :
    boothStageTerm R t n →ₗ[R] boothStageTerm R s n := by
  classical
  exact (Finsupp.restrictDom R R (boothStageCells s n)).comp (boothStageTerm R t n).subtype

omit [DecidableEq (Sigma I)] in
theorem boothStageRetraction_comp (h : s ⊆ t) (n : ℕ) :
    (boothStageRetraction R (s:=s) (t:=t) n).comp (boothStageInclusion R h n) =
      LinearMap.id := by
  classical
  change (Finsupp.restrictDom R R (boothStageCells s n)).comp (boothStageTerm R s n).subtype =
    LinearMap.id
  exact Finsupp.restrictDom_comp_subtype (boothStageCells s n)

end Transition

/-! The actual boundedness used for a finite stage is by its largest
degree, not by making an unverified countable exhaustion. -/

omit [DecidableEq (Sigma I)] in
theorem boothStageTerm_eq_zero_above (s : Finset (Sigma I)) (n : ℕ)
    (h : s.sup Sigma.fst < n) (x : boothStageTerm R s n) : x = 0 := by
  apply Subtype.ext
  change x.val = 0
  apply Finsupp.ext
  intro j
  rw [Finsupp.zero_apply]
  by_contra hj
  have hm : j ∈ x.val.support := Finsupp.mem_support_iff.mpr hj
  have hp : (⟨n,j⟩ : Sigma I) ∈ s := x.property hm
  have hn : n ≤ s.sup Sigma.fst := Finset.le_sup (f := Sigma.fst) hp
  exact (not_le_of_gt h) hn

#print axioms boothStageD_le
#print axioms boothStageRestrictedD_val
#print axioms boothStageRetraction_comp
#print axioms boothStageTerm_eq_zero_above
end HigherReconstruction.PCTensor.Words
end
