import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedKernelWords21
import Mathlib.LinearAlgebra.Quotient.Basic

/-! The actual inverse-direction readback on the ordered coefficient
quotient by the two explicitly displayed COS kernel word shapes.
Both the source degree and the two target μ vertices are retained.
This proves one direction, not injectivity or the differential square. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

theorem relativeCOSOrderedReadBack_span_le_ker21 (i j : Slot.{0}) (n : ℤ) :
    relativeCOSOrderedKernelSpan21 S K i j n ≤
      LinearMap.ker (relativeCOSOrderedPositiveReadBack21 S K i j n) := by
  apply Submodule.span_le.mpr
  intro v hv
  change RelativeCOSOrderedKernelWord21 S K i j n v at hv
  apply LinearMap.mem_ker.mpr
  cases hv with
  | insertion t pre post hne hp hq pins pdel dins ddel =>
    rw [map_sub, sub_eq_zero]
    apply Subtype.ext
    rw [relativeCOSOrderedPositiveReadBack_atom21, relativeCOSOrderedPositiveReadBack_atom21]
    exact relativeCOSReadBack_insertLocalUnit21 S K pre post hp hq hne
  | high a b pre post hu hl p d =>
    apply Subtype.ext
    exact (relativeCOSOrderedPositiveReadBack_atom21 S K i j n (pre ++ (b :: post))
      (fun h => List.cons_ne_nil _ _ (List.append_eq_nil_iff.mp h).2) p d).trans
        (relativeCOSReadBack_highContext21 S K pre post a b hu hl)

abbrev RelativeCOSOrderedWordQuotient21 (i j : Slot.{0}) (n : ℤ) :=
    ↥(relativeOrderedPositiveWordSupport21 S K i j n) ⧸
      relativeCOSOrderedKernelSpan21 S K i j n

def relativeCOSOrderedQuotientReadBack21 (i j : Slot.{0}) (n : ℤ) :
    RelativeCOSOrderedWordQuotient21 S K i j n →ₗ[K]
      ↥(relativeProjectedCorner21 S K i j ⊓ relativeNormalIntegralImage21 S K n) := by
  let U := relativeOrderedPositiveWordSupport21 S K i j n
  let V := relativeProjectedCorner21 S K i j ⊓ relativeNormalIntegralImage21 S K n
  let P : Submodule K ↥U := relativeCOSOrderedKernelSpan21 S K i j n
  let f : ↥U →ₗ[K] ↥V := relativeCOSOrderedPositiveReadBack21 S K i j n
  have hf : P ≤ LinearMap.ker f := by
    change relativeCOSOrderedKernelSpan21 S K i j n ≤
      LinearMap.ker (relativeCOSOrderedPositiveReadBack21 S K i j n)
    exact relativeCOSOrderedReadBack_span_le_ker21 S K i j n
  exact (show (↥U ⧸ P) →ₗ[K] ↥V from P.liftQ f hf)

theorem relativeCOSOrderedQuotientReadBack_mk21 (i j : Slot.{0}) (n : ℤ)
    (x : relativeOrderedPositiveWordSupport21 S K i j n) :
    relativeCOSOrderedQuotientReadBack21 S K i j n
      ((relativeCOSOrderedKernelSpan21 S K i j n).mkQ x) =
      relativeCOSOrderedPositiveReadBack21 S K i j n x := by
  rw [relativeCOSOrderedQuotientReadBack21, Submodule.liftQ_apply]

#print axioms relativeCOSOrderedReadBack_span_le_ker21
#print axioms relativeCOSOrderedQuotientReadBack21
#print axioms relativeCOSOrderedQuotientReadBack_mk21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
