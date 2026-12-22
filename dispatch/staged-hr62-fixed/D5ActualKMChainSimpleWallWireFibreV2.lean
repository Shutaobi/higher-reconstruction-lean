import D5ActualKMChainSimpleWallLineContraction

/-! Functorial lift of each actual glued wall line to the actual Wire
base change, expressed using its universal square. No unprovided
global HasPullbacks instance for schemes is needed or assumed. -/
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

def actualKMChainSimpleWallLineToWireFibre :
    markedP1 (ActualKMChainSimpleWallBase K j) ⟶ Y :=
  h.lift (actualKMChainSimpleWallLineToOriginal K j)
    (lineToBase (ActualKMChainSimpleWallBase K j)) (actualKMChainSimpleWallLineToOriginal_wire K j)

theorem actualKMChainSimpleWallLineToWireFibre_fst :
    actualKMChainSimpleWallLineToWireFibre K j h ≫ f = actualKMChainSimpleWallLineToOriginal K j := by
  simp only [actualKMChainSimpleWallLineToWireFibre, IsPullback.lift_fst]

theorem actualKMChainSimpleWallLineToWireFibre_snd :
    actualKMChainSimpleWallLineToWireFibre K j h ≫ g = lineToBase (ActualKMChainSimpleWallBase K j) := by
  simp only [actualKMChainSimpleWallLineToWireFibre, IsPullback.lift_snd]

#print axioms actualKMChainSimpleWallLineToWireFibre_fst
#print axioms actualKMChainSimpleWallLineToWireFibre_snd
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
