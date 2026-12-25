import HigherReconstruction.PaperJoins.Sec085NativeRegularSquareGivesOldAction
import HigherReconstruction.PaperJoins.Sec085FullPhysicalStrictFunctorGivesOldRoof

/-! The target is used only through its actual three-arrow coordinates
and ordinary Morita fibrancy. For the honest full dg subcategory of
perfect modules, all source triangle and finite-sum facts are theorems.
The factorization is an actual strict map in the initially chosen display. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open CategoryTheory HHPrimitive.COS HHBarMap.DGSide Periodic PointRecovery.Morita
open Periodic.Cat
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000
variable {k : Type} [Field k] {D : AlgebraDG k} {P Y : Periodic.Cat.World.{0,1} k}

/-- Describes how the chosen source reads its *own* dg cones,
not a claimed extension, an output triangle law, or a comparison functor. -/
abbrev ActualKellerSourceReadsOwnThreeArrowCones85 (P : Periodic.Cat.World.{0,1} k) : Prop :=
  ∀ {X Y Z : P.O} {a : P.G.Hom X Y} {b : P.G.Hom Y Z} {c : P.G.Hom Z X}, P.G.Triangle a b c →
    ∃ t : P.B.chain.table.Test X Y Z, ∃ ht : t.represents,
      a = (P.B.gradeClass X Y 0 (Table.degreeZero t.f)).val ∧
      b = (P.B.gradeClass Y Z 0 (Table.degreeZero t.i)).val ∧
      c = (P.B.gradeClass Z X (0+1) (actualNativeTestConnectingClass31 t ht)).val

def actualNativeRegularLiftOnInitialSourceDisplay85
    (F : KellerTabuada410ModelFrame85 (NativeLargeDGCat85 k))
    (a : KellerOneObjectAction85 D P) (psi : KellerOneObjectAction85 D Y)
    (cof : F.trivialCof (nativeLiftedMarkedBoothAction85 a))
    (fib : F.MoritaFibrant (nativeOriginalLiftedWorld85 Y))
    (span : ∀ X Z, DirectSum.IsInternal (P.G.space k X Z))
    (source : ActualKellerSourceReadsOwnThreeArrowCones85 P)
    (target : DG.GenuineOldPeriodicDGRead85 Y.B) :
    {g : KellerNativeMap85 P.B.withRawVacantTriangles85.world Y //
      (actualKellerOriginalActionWithInitialDisplay85 a).post g = psi} := by
  let G := nativeKellerRegularLiftWithoutPointDictionary85 F a psi cof fib
  have t : actualThreeArrowLawOfPhysicalStrictTable85 P.B Y.B
      (actualUnliftEveryNativeStrictMap85 G.val) span := by
    intro X Z W b₁ b₂ b₃ ht
    exact actualStrictArrowReadsEveryOwnTableRepresentedTriangle85 P.B Y.B
      (actualUnliftEveryNativeStrictMap85 G.val) span source target ht
  exact ⟨actualOldNativeKellerMapOnChosenSourceRawDisplay85 G.val span t,
    actualOriginalKellerRegularSquareOnOldAction85 a psi G.val G.property span t⟩

section Full
variable {O : Type 1} (S : Table.{0,0,1} k O) (p : O → Prop)

def actualNativeRegularRightLiftAtChosenPhysicalFullSource85
    (F : KellerTabuada410ModelFrame85 (NativeLargeDGCat85 k))
    (a : KellerOneObjectAction85 D ((actualNativeTableOldWorld85 S).B.full p).world) (psi : KellerOneObjectAction85 D Y)
    (cof : F.trivialCof (nativeLiftedMarkedBoothAction85 a))
    (fib : F.MoritaFibrant (nativeOriginalLiftedWorld85 Y))
    (target : DG.GenuineOldPeriodicDGRead85 Y.B) :
    {g : KellerNativeMap85 ((actualNativeTableOldWorld85 S).B.full p).withRawVacantTriangles85.world Y //
      (actualKellerOriginalActionWithInitialDisplay85 a).post g = psi} :=
  actualNativeRegularLiftOnInitialSourceDisplay85 F a psi cof fib
    (actualNativeFullSubcategoryHomIsInternal85 S p)
    (fun h => actualFullOldWorldThreeArrowTestInOwnChains85 S p h) target

#print axioms actualNativeRegularLiftOnInitialSourceDisplay85
#print axioms actualNativeRegularRightLiftAtChosenPhysicalFullSource85
end Full
end HigherReconstruction.PeifferBar.Adjoined
end