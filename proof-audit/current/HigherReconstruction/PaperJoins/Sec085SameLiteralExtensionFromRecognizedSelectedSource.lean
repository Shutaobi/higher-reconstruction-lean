import HigherReconstruction.PaperJoins.Sec085NativeActualBoothPerfectExtensionAtLiteralWord
import HigherReconstruction.PaperJoins.Sec085SameSelectedPerfectSourcePhysicalUniversalPair
import HigherReconstruction.PaperJoins.Sec085GenuineOldPeriodicDGCoordinateRead

/-! Assemble the exact same-literal-B extension from the actual u,
its exact marked regular restriction and source shifts, plus the
genuine same selected source model and uniform named universal theorem.
The target is the physical full thick class around u.f u.Q in the
original canonical SY world, with its own genuine three-arrow read.
No target-specific Descends, ExtendsTo or second Booth comparison
is supplied. The target pre/Kar proofs can be consumed directly from
the independently constructed actual native Orlov model. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HigherReconstruction.Periodic HigherReconstruction.Periodic.Cat HigherReconstruction.Periodic.Cat.DG
open HigherReconstruction.PointRecovery.Morita HHPrimitive.COS HHBarMap.DGSide
open HigherReconstruction.Characteristic.K.HExt.Polar BRTV BRTV.Fibre
open BRTV.SYStalk.OmegaCup31 BRTV.SYStalk.StalkBounded BRTV.BoundedCoh BRTV.BoundedQuotient
open HigherReconstruction.PeifferBar.Adjoined (GenuineHZeroKaroubian85)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 180000
variable (k R M : Type) [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
  [AddCommGroup M] [Module R M] [Module.Finite R M] [Module k M] [IsScalarTower k R M]
variable (Perf : Cat.Perfect.{0,1} k)
variable (B : NativeLiteralWordBoothComparison85 k R M)
abbrev actualSameLiteralBoothThickTarget85
    (u : ActualRegularBoothFunctorAtQuotient85
      (actualOriginalSYChosenFiniteModuleQuotient85 k R) Perf M) :=
  let S := actualOriginalSYChosenFiniteModuleQuotient85 k R
  S.Y.B.full (S.Y.G.thickOf (u.f u.Q))
variable (u : ActualRegularBoothFunctorAtQuotient85
  (actualOriginalSYChosenFiniteModuleQuotient85 k R) Perf M)

def actualNativeLiteralRightExtensionFromRecognizedSelectedSource85
    (reads : NativeKellerSelectedQuotientRead85 Perf (full (actualSYBoothSourceData85 k R M)))
    (dr : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (pub : PublishedPhysicalDGUniversal85 k)
    (restriction : ∀ (n : ℤ) (z : H (full (actualSYBoothSourceData85 k R M)) n),
      u.column.transport n
        (u.F.atDeg u.Q u.Q n ((Perf.perf (full (actualSYBoothSourceData85 k R M))).B.cohom u.Q u.Q n (u.src.f.onH n z))) =
      (actualOriginalSYChosenFiniteModuleQuotient85 k R).Y.B.cohom (actualSYBoothColumnLabel85 k R M) (actualSYBoothColumnLabel85 k R M) n (B.transported.onH n z))
    (shifts : (Perf.perf (full (actualSYBoothSourceData85 k R M))).G.Shifts)
    (targetPre : (actualSameLiteralBoothThickTarget85 k R M Perf u).chain.table.Pretriangulated)
    (targetKar : GenuineHZeroKaroubian85 (Table.OriginalHZeroObj31
      (actualSameLiteralBoothThickTarget85 k R M Perf u).chain.table)) :
    NativeActualBoothPerfectExtensionAtLiteralWord85 k R M Perf B := by
  let L₀ := actualSameLiteralBoothThickTarget85 k R M Perf u
  have targetRead : GenuineOldPeriodicDGRead85 L₀ :=
    actualNativeFullWorldHasGenuinePeriodicRead85
      (actualSYReferenceSingularity31 k (R:=R)).model.dg
      ((actualOriginalSYChosenFiniteModuleQuotient85 k R).Y.G.thickOf (u.f u.Q))
  have e := actualNativeSelectedKellerQuotientExtends85 Perf (full (actualSYBoothSourceData85 k R M)) reads dr pub L₀
    targetRead targetPre targetKar
  exact ⟨u,restriction,shifts,e.1,e.2⟩

#print axioms actualNativeLiteralRightExtensionFromRecognizedSelectedSource85
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end
