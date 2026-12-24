import HigherReconstruction.PaperJoins.Sec031OriginalArbitraryFullOddTaylorMCValues
import HigherReconstruction.PaperJoins.Sec031OriginalTrueDRFullPiZeroEquivalenceOnFixedLifts
noncomputable section
set_option maxRecDepth 3000
set_option maxHeartbeats 1800000
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open PolyComparison PolyComparison.Flow
open Stage.Shift.DR Stage.Shift.DR.Simplicial
variable {k I K : Type} [Field k] [Fintype I] [DecidableEq I] [CharZero k] [Field K] [LinearOrder K]

/-- The full pi-zero bijection is realized by the exact original convergent
odd Taylor series previously constructed.  No strict homotopy inverse,
universal representative lift or extra identification of the odd target is assumed. -/
theorem actualOriginalCompleteOddMCComponentEquivalence31
    (A:Star.Analytic K k) (o:Weight.Labels I) (P:Palette k I) (cf:Unsuspend.PropositionA5 A o P)
    (dr:ActualDRPiZero31 k I) {W:ℕ} (hw:1<W) :
    ∃ E:Quotient (sourceEq o W k) ≃ Quotient (originalSideArrayComponentSetoid31 P .odd (W:ℤ)),
      ∀ x:Left o W k, E (Quotient.mk _ x)=Quotient.mk _
        (⟨genuineOriginalFullFixedMCValue31 A o P hw x,
          (everyOriginalOddTaylorVertexHasZeroPhysicalCurvature31 A o P cf hw x).2⟩:Vert P .odd (W:ℤ)) := by
  let T:=(Cubic.selected A o P).flow hw
  let B (x:Left o W k):Vert P .fixed (W:ℤ):=
    ⟨genuineOriginalFullFixedMCValue31 A o P hw x,
      (everyOriginalOddTaylorVertexHasZeroPhysicalCurvature31 A o P cf hw x).1⟩
  have g:T.DG o:=Stage.Shift.selected_dg A o P hw
    ((Grid.Sym.Power.Slice.Indexed.seven_iff_A5 A o P).mpr ((Unsuspend.dictionary A o P).mp cf))
  have q:=Stage.every_of_same (Stage.Shift.selected_first A o P hw)
  have mark (x:Left o W k):HigherReconstruction.OddRoof.Taylor.restrict P (B x).val=T.star x.val:=
    originalPositiveFixedTaylorSumHasExactlyTheOriginalEvenSum31 T x.val
      (((Weight.point_iff o _).mp x.property).1)
  obtain ⟨E,h⟩:=genuineDRMarkedFixedLiftHasBijectiveFullOddComponents31 dr T g q.quasi B mark
  exact ⟨E,fun x=>h x⟩

#print axioms actualOriginalCompleteOddMCComponentEquivalence31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
