import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeNormalDegreeTag21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeNormalIntegralImage21
import Mathlib.Algebra.DirectSum.Decomposition

/-! The actual degree images in the original relative quotient are
independent. Coefficient extraction is the left inverse on its own degree
and kills the other images. This does not assert that they exhaust the quotient. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

theorem relativeNormalDegreeTag_onImage21 {n : ℤ} {z : RelativeNormalBlockAlgebra21 S K}
    (hz : z ∈ relativeNormalIntegralImage21 S K n) :
    relativeNormalDegreeTag21 S K z = AddMonoidAlgebra.single n z := by
  obtain ⟨x,hx,e⟩ := Submodule.mem_map.mp hz
  change relativeNormalBlockMk21 S K x = z at e
  rw [← e]
  exact relativeNormalDegreeTag_mk_homogeneous21 S K hx

def relativeNormalDegreeCoefficient21 (n : ℤ) :
    RelativeNormalBlockAlgebra21 S K →ₗ[K] RelativeNormalBlockAlgebra21 S K :=
  (Finsupp.lapply n : RelativeNormalDegreeCoeffs21 S K →ₗ[K] RelativeNormalBlockAlgebra21 S K).comp
    (relativeNormalDegreeTag21 S K).toLinearMap

theorem relativeNormalDegreeCoefficient_hit21 {n : ℤ} {z : RelativeNormalBlockAlgebra21 S K}
    (hz : z ∈ relativeNormalIntegralImage21 S K n) : relativeNormalDegreeCoefficient21 S K n z = z := by
  change (relativeNormalDegreeTag21 S K z) n = z
  exact (congrArg (fun f : RelativeNormalDegreeCoeffs21 S K => f n)
    (relativeNormalDegreeTag_onImage21 S K hz)).trans Finsupp.single_eq_same

theorem relativeNormalDegreeCoefficient_miss21 {m n : ℤ} {z : RelativeNormalBlockAlgebra21 S K}
    (hz : z ∈ relativeNormalIntegralImage21 S K m) (hn : n ≠ m) :
    relativeNormalDegreeCoefficient21 S K n z = 0 := by
  change (relativeNormalDegreeTag21 S K z) n = 0
  exact (congrArg (fun f : RelativeNormalDegreeCoeffs21 S K => f n)
    (relativeNormalDegreeTag_onImage21 S K hz)).trans (Finsupp.single_eq_of_ne hn)

theorem relativeNormalIntegralImage_independent21 : iSupIndep (relativeNormalIntegralImage21 S K) := by
  rw [iSupIndep_def]
  intro n
  apply Submodule.disjoint_def.mpr
  intro z hn hz
  have hk : (⨆ j : ℤ, ⨆ (_ : j ≠ n), relativeNormalIntegralImage21 S K j) ≤
      LinearMap.ker (relativeNormalDegreeCoefficient21 S K n) := by
    apply iSup_le
    intro j
    apply iSup_le
    intro hj x hx
    exact relativeNormalDegreeCoefficient_miss21 S K hx hj.symm
  exact (relativeNormalDegreeCoefficient_hit21 S K hn).symm.trans (hk hz)

#print axioms relativeNormalDegreeTag_onImage21
#print axioms relativeNormalDegreeCoefficient21
#print axioms relativeNormalDegreeCoefficient_hit21
#print axioms relativeNormalDegreeCoefficient_miss21
#print axioms relativeNormalIntegralImage_independent21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
