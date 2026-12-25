import HigherReconstruction.PaperJoins.Sec085NativeKellerRegularLiftWithoutPointDictionary
import HigherReconstruction.PaperJoins.Sec085PhysicalStrictToOldRoofOnUnmodifiedEndpoints
import HigherReconstruction.DiagonalBRTVTableHomLiftDownChain31

/-! On an initially chosen per(Q) raw display the strict native lift is an
actual strict old arrow, not just a roof. Both total maps are forced by the
native chain map; evaluate the dg arrow at the actual regular coefficient. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open CategoryTheory HHPrimitive.COS HHBarMap.DGSide Periodic PointRecovery.Morita
open Periodic.Cat
open TableHomLift31 (downChain31 componentEquiv)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
variable {k : Type} [Field k] {P Y : Periodic.Cat.World.{0,1} k}

def actualUnliftEveryNativeStrictMap85
    (g : nativeOriginalLiftedWorld85 P ⟶ nativeOriginalLiftedWorld85 Y) :
    P.B.chain.table.StrictConeFunctor31 Y.B.chain.table g.obj where
  map X Z := downChain31 (g.strict.map X Z)
  unit X := congrArg ULift.down (g.strict.unit X)
  comp e x y := congrArg ULift.down (g.strict.comp e (ULift.up x) (ULift.up y))

variable (g : nativeOriginalLiftedWorld85 P ⟶ nativeOriginalLiftedWorld85 Y)
  (span : ∀ X Z, DirectSum.IsInternal (P.G.space k X Z))
  (tri : actualThreeArrowLawOfPhysicalStrictTable85 P.B Y.B (actualUnliftEveryNativeStrictMap85 g) span)

/-- Dist on H* and all three original arrows are retained verbatim;
the only changed flag is the auxiliary triangle relation on unclosed cochains. -/
def actualOldNativeKellerMapOnChosenSourceRawDisplay85 :
    KellerNativeMap85 P.B.withRawVacantTriangles85.world Y :=
  ⟨g.obj, actualOldCohomFunctorOfPhysicalStrictTable85 P.B Y.B (actualUnliftEveryNativeStrictMap85 g) span tri,
    actualOldStrictFromChainsAndOriginalTriangleLaw85 P.B.withRawVacantTriangles85 Y.B
      (actualStrictDGTableLiftFromSeparateRawPresentation85 (A:=P.B.chain) (D:=Y.B.chain)
        (actualUnliftEveryNativeStrictMap85 g)) span tri⟩

def actualKellerOriginalActionWithInitialDisplay85 {D : AlgebraDG k} (a : KellerOneObjectAction85 D P) :
    KellerOneObjectAction85 D P.B.withRawVacantTriangles85.world := ⟨a.pt,a.act⟩

theorem actualChosenKellerMapComputesEveryOriginalCoefficient85 {D : AlgebraDG k}
    (a : KellerOneObjectAction85 D P) (n : ℤ) (x : D.W n) :
    ((actualKellerOriginalActionWithInitialDisplay85 a).post
      (actualOldNativeKellerMapOnChosenSourceRawDisplay85 g span tri)).act.alg x.val =
    (((g.strict.map a.pt a.pt).app n (componentEquiv (P.B.chain.table.hom a.pt a.pt) n
      (⟨a.act.alg x.val,a.act.grade x.property⟩ : (P.B.chain.table.hom a.pt a.pt).X n))).down).val := by
  exact actualStrictTableTotalHomMapOnSummand85 (A:=P.B.chain) (D:=Y.B.chain)
    (actualUnliftEveryNativeStrictMap85 g) a.pt a.pt n
    (⟨a.act.alg x.val,a.act.grade x.property⟩ : P.B.chain.raw.space k a.pt a.pt n)

#print axioms actualUnliftEveryNativeStrictMap85
#print axioms actualOldNativeKellerMapOnChosenSourceRawDisplay85
#print axioms actualChosenKellerMapComputesEveryOriginalCoefficient85
end HigherReconstruction.PeifferBar.Adjoined
end
