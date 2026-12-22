import Mathlib.LinearAlgebra.Finsupp.Supported
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarLengthLayer21

/-! Read the exact next-length coefficients of the original filtered
normalized algebra. Its kernel is the literal lower submodule, and
the original inverse clean coordinates supply every coefficient vector. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular
variable {J : ℤ → Type}

def normalizedCobExactCoeffIndices21 (u : Sigma J) (n : ℕ) :
    Set (FreeMonoid (CleanBlock21 u)) :=
  {w | normalizedCobCleanLetterLength21 u w = n+1}

def normalizedCobExactCoefficients21 (k : Type) [Field k] (u : Sigma J) (n : ℕ) :
    Submodule k (Words k (CleanBlock21 u)) :=
  Finsupp.supported k k (normalizedCobExactCoeffIndices21 u n)

variable {k : Type} [Field k] (u : Sigma J)

def normalizedCobLengthCoefficientRead21 (n : ℕ) :
    normalizedCobLengthAtMost21 k u (n+1) →ₗ[k] normalizedCobExactCoefficients21 k u n := by
  letI : DecidablePred (· ∈ normalizedCobExactCoeffIndices21 u n) :=
    fun w => Nat.decEq (normalizedCobCleanLetterLength21 u w) (n+1)
  exact (Finsupp.restrictDom k k (normalizedCobExactCoeffIndices21 u n)).comp
    ((normalizedCobCleanWordCoordinates21 k u).toLinearEquiv.toLinearMap.comp
      (normalizedCobLengthAtMost21 k u (n+1)).subtype)

theorem normalizedCobLengthCoefficientRead_coeff21 (n : ℕ)
    (x : normalizedCobLengthAtMost21 k u (n+1)) (w : FreeMonoid (CleanBlock21 u)) :
    (normalizedCobLengthCoefficientRead21 u n x).val w =
      if normalizedCobCleanLetterLength21 u w = n+1
      then normalizedCobCleanWordCoordinates21 k u x.val w else 0 := rfl

theorem normalizedCobLengthCoefficientRead_ker21 (n : ℕ) :
    LinearMap.ker (normalizedCobLengthCoefficientRead21 (k:=k) u n) =
      normalizedCobLengthBelowInSucc21 k u n := by
  ext x
  constructor
  · intro hx
    have hz : normalizedCobLengthCoefficientRead21 u n x = 0 := LinearMap.mem_ker.mp hx
    change x.val ∈ normalizedCobLengthAtMost21 k u n
    apply (mem_normalizedCobLengthAtMost21 u n x.val).mpr
    intro w hw
    have hle := (mem_normalizedCobLengthAtMost21 u (n+1) x.val).mp x.property w hw
    by_contra h
    have he : normalizedCobCleanLetterLength21 u w = n+1 := by omega
    have hzero : (normalizedCobLengthCoefficientRead21 u n x).val w = 0 :=
      congrArg (fun z : normalizedCobExactCoefficients21 k u n => z.val w) hz
    rw [normalizedCobLengthCoefficientRead_coeff21,if_pos he] at hzero
    exact (Finsupp.mem_support_iff.mp hw) hzero
  · intro hx
    have hlow : x.val ∈ normalizedCobLengthAtMost21 k u n := hx
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    apply Finsupp.ext
    intro w
    refine (normalizedCobLengthCoefficientRead_coeff21 u n x w).trans ?_
    by_cases he : normalizedCobCleanLetterLength21 u w = n+1
    · rw [if_pos he]
      by_contra h
      have hle := (mem_normalizedCobLengthAtMost21 u n x.val).mp hlow w
        (Finsupp.mem_support_iff.mpr h)
      omega
    · exact if_neg he

theorem normalizedCobLengthCoefficientRead_surj21 (n : ℕ) :
    Function.Surjective (normalizedCobLengthCoefficientRead21 (k:=k) u n) := by
  intro y
  let E := normalizedCobCleanWordCoordinates21 k u
  let z := E.symm y.val
  have hE : E z = y.val := E.apply_symm_apply y.val
  have hys : ∀ w ∈ y.val.support, normalizedCobCleanLetterLength21 u w = n+1 :=
    (Finsupp.mem_supported k y.val).mp y.property
  have hz : z ∈ normalizedCobLengthAtMost21 k u (n+1) := by
    apply (mem_normalizedCobLengthAtMost21 u (n+1) z).mpr
    intro w hw
    have hw' : w ∈ (E z).support := hw
    rw [hE] at hw'
    exact le_of_eq (hys w hw')
  let x : normalizedCobLengthAtMost21 k u (n+1) := ⟨z,hz⟩
  refine ⟨x,?_⟩
  apply Subtype.ext
  apply Finsupp.ext
  intro w
  have hx : normalizedCobCleanWordCoordinates21 k u x.val = y.val := hE
  rw [normalizedCobLengthCoefficientRead_coeff21,hx]
  by_cases he : normalizedCobCleanLetterLength21 u w = n+1
  · exact if_pos he
  · exact (if_neg he).trans (((Finsupp.mem_supported' k y.val).mp y.property w he).symm)

#print axioms normalizedCobLengthCoefficientRead_coeff21
#print axioms normalizedCobLengthCoefficientRead_ker21
#print axioms normalizedCobLengthCoefficientRead_surj21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
