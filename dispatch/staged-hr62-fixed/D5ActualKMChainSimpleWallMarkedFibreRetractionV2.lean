import D5ActualKMChainSimpleWallGlobalRawFactor
import D5ActualKMChainSimpleWallWireFibre
import D5ActualMarkedRelativeLineFibreRetraction

/-! The genuinely chosen jth original ambient factor retracts the
corresponding wall line in any actual Wire-fibre square, not a fake
nominal pullback instance. The four actual line maps are fixed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMNamedSixFaithfulTarget HROriginalSecondSixthGlue
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (K : Type u) [Field K] [CharZero K] (j : Fin 4)
variable {Y : Scheme.{u}} {f : Y ⟶ literalSixChartScheme K}
  {g : Y ⟶ lineBase (ActualKMChainSimpleWallBase K j)}
  (h : IsPullback f g (originalSixWireProjection K) (actualKMChainSimpleWallPointToWire K j))

def actualKMChainSimpleWallWireFibreFactor : Y ⟶ markedP1 (ActualKMChainSimpleWallBase K j) :=
  nativeLineFibreFactor (originalSixWireProjection K)
    (Ideal.Quotient.mk (HROriginalWireBase.EquationIdeal K)) (actualKMChainSimpleWallWirePointRead K j)
    (actualKMChainSimpleWallRawFactor K j) (actualKMChainSimpleWallRawFactor_over_wire K j) f g h.w

theorem actualKMChainSimpleWallWireFibreFactor_section :
    actualKMChainSimpleWallLineToWireFibre K j h ≫ actualKMChainSimpleWallWireFibreFactor K j h =
      𝟙 (markedP1 (ActualKMChainSimpleWallBase K j)) := by
  unfold actualKMChainSimpleWallWireFibreFactor
  apply nativeLineFibreFactor_retracts
  · calc
      _ = actualKMChainSimpleWallLineToOriginal K j ≫ actualKMChainSimpleWallRawFactor K j := by
        rw [← Category.assoc, actualKMChainSimpleWallLineToWireFibre_fst K j h]
      _ = _ := actualKMChainSimpleWallLineToOriginal_reads_factor K j
  · exact actualKMChainSimpleWallLineToWireFibre_snd K j h

#print axioms actualKMChainSimpleWallWireFibreFactor_section
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
