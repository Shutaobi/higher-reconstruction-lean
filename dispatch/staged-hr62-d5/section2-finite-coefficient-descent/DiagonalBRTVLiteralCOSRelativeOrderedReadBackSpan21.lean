import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedKernelWords21

/-! The physical-audited original two-word-shape span is killed by the same typed read-back, separated from quotient elaboration. -/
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

#print axioms relativeCOSOrderedReadBack_span_le_ker21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
