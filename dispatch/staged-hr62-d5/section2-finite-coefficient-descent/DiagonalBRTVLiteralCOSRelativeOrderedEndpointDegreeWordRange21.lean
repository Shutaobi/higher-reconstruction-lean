import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedEndpointDegreeRejectWord21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedQuotientReadBack21

/-! At the fixed original indices and degree, every literal
two-unit sandwiched word reads into the ambient image of the
same ordered readback: accepted words have their actual atom,
while rejected words have zero value under the same μ. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

def relativeCOSOrderedQuotientReadBackAmbient21 (i j : Slot.{0}) (n : ℤ) :
    RelativeCOSOrderedWordQuotient21 S K i j n →ₗ[K] RelativeNormalBlockAlgebra21 S K :=
  (relativeProjectedCorner21 S K i j ⊓ relativeNormalIntegralImage21 S K n).subtype.comp
    (relativeCOSOrderedQuotientReadBack21 S K i j n)

theorem relativeCOSOrderedLiteralSandwich_mem_readBackRange21 (i j : Slot.{0}) (n : ℤ)
    (bs : List (NonemptyBlock21 (relativeRawDegreeIndex21 S)))
    (hn : rawCobBlockWeight21 bs = n) :
    relativeNormalBlockMk21 S K
        (rawCobBlockWord21 K (relativeCOSOrderedLiteralSandwichWord21 S i j bs)) ∈
      LinearMap.range (relativeCOSOrderedQuotientReadBackAmbient21 S K i j n) := by
  classical
  let w := relativeCOSOrderedLiteralSandwichWord21 S i j bs
  by_cases h : relativeCOSOrderedDetectorAccepts21 S i j n (FreeMonoid.ofList w)
  · have hne : w ≠ [] := h.1
    have hp : S.matrixIncidence.Path i j ((w.map (relativeOldBlock21 S)).flatten) := h.2.1
    have hd : rawCobBlockWeight21 w = n := h.2.2
    let a := relativeOrderedPositiveWordAtom21 S K i j n w hne hp hd
    let P := relativeCOSOrderedKernelSpan21 S K i j n
    refine LinearMap.mem_range.mpr ⟨P.mkQ a,?_⟩
    change (relativeCOSOrderedQuotientReadBack21 S K i j n (P.mkQ a)).val =
      relativeNormalBlockMk21 S K (rawCobBlockWord21 K w)
    rw [relativeCOSOrderedQuotientReadBack_mk21 S K i j n a]
    exact relativeCOSOrderedPositiveReadBack_atom21 S K i j n w hne hp hd
  · rw [relativeCOSOrderedLiteralSandwich_reject_mu_zero21 S K i j n bs hn h]
    exact Submodule.zero_mem _

#print axioms relativeCOSOrderedQuotientReadBackAmbient21
#print axioms relativeCOSOrderedLiteralSandwich_mem_readBackRange21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
