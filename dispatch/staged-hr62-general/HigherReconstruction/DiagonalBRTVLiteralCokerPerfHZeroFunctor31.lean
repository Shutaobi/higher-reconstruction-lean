import HigherReconstruction.DiagonalBRTVLiteralKoszulPerfClass31
import HigherReconstruction.DiagonalBRTVLiteralClosedCokerLaws31

/-! The genuine H⁰ of the literal matrix model has a coker functor to
the actual second K localization. Its arrows are original ordinary
cokernel maps, and both object/arrow readbacks are fixed. No relation
to an arbitrary preselected dg target is assumed. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita BoundedCoh CategoryTheory
open DiagonalClasses (cls exacts pick cls_pick)
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) {Q T : Z2.Label F}
set_option maxHeartbeats 900000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

private abbrev literalPerfCat31 (F : P k I) := Z2.literal (algebraMap k (P k I)) F
private abbrev literalPerfTable31 (F : P k I) := (literalPerfCat31 F).dg
local notation "ℒ" => literalPerfTable31 F

abbrev literalCokerMarked31 (Q : Z2.Label F) : OriginalCohCat31 R := ⟨s.entryCok Q.down⟩

abbrev literalCokerRoute31 : OriginalCohCat31 R ⥤ nativeKoszulSecondDerived31 s :=
  originalStalkPerfFunctor31 R ⋙ nativeKoszulAfterPerf31 s

def literalCokerPerfHZeroMap31 (z : (ℒ).Hom Q T 0) :
    (literalCokerRoute31 s).obj (literalCokerMarked31 s Q) ⟶
      (literalCokerRoute31 s).obj (literalCokerMarked31 s T) :=
  literalKoszulCokPerfArrow31 s (pick ((ℒ).hom Q T) 0 z)

theorem literalCokerPerfHZeroMap_cls31
    (hnz : Function.Injective (fun p : P k I => F*p)) (x : (ℒ).ZMap Q T 0) :
    literalCokerPerfHZeroMap31 s (Table.degreeZero x) = literalKoszulCokPerfArrow31 s x :=
  literalKoszulCokPerfArrow_eq_of_class31 s _ x hnz
    (cls_pick (Table.degreeZero x))

def literalCokerPerfHZeroFunctor31 (hnz : Function.Injective (fun p : P k I => F*p)) :
    OriginalTableHZero31 (literalPerfCat31 F) ⥤ nativeKoszulSecondDerived31 s where
  obj A := (literalCokerRoute31 s).obj (literalCokerMarked31 s A.obj)
  map x := literalCokerPerfHZeroMap31 s x
  map_id A := by
    let D := literalCokerRoute31 s
    let z := literalClosedUnit31 A.obj
    change literalCokerPerfHZeroMap31 s (Table.degreeZero z) =
      𝟙 (D.obj (literalCokerMarked31 s A.obj))
    rw [literalCokerPerfHZeroMap_cls31 s hnz]
    calc
      _ = D.map (𝟙 (literalCokerMarked31 s A.obj)) :=
        congrArg D.map (onLiteralClosedCoker_unit31 s A.obj)
      _ = _ := D.map_id _
  map_comp {A B C} f g := by
    let D := literalCokerRoute31 s
    obtain ⟨x,rfl⟩ := (exacts ((ℒ).hom A.obj B.obj) 0).mkQ_surjective f
    obtain ⟨y,rfl⟩ := (exacts ((ℒ).hom B.obj C.obj) 0).mkQ_surjective g
    change literalCokerPerfHZeroMap31 s (Table.comp (ℒ) (zero_add (0:ℤ))
      (cls ((ℒ).hom B.obj C.obj) 0 y) (cls ((ℒ).hom A.obj B.obj) 0 x)) =
      literalCokerPerfHZeroMap31 s (Table.degreeZero x) ≫
        literalCokerPerfHZeroMap31 s (Table.degreeZero y)
    rw [Table.comp_cls]
    change literalCokerPerfHZeroMap31 s (Table.degreeZero ((ℒ).zcomp (zero_add (0:ℤ)) y x)) =
      literalCokerPerfHZeroMap31 s (Table.degreeZero x) ≫
        literalCokerPerfHZeroMap31 s (Table.degreeZero y)
    rw [literalCokerPerfHZeroMap_cls31 s hnz,literalCokerPerfHZeroMap_cls31 s hnz,
      literalCokerPerfHZeroMap_cls31 s hnz]
    let p : literalCokerMarked31 s A.obj ⟶ literalCokerMarked31 s B.obj :=
      s.onLiteralClosedCoker31 x
    let q : literalCokerMarked31 s B.obj ⟶ literalCokerMarked31 s C.obj :=
      s.onLiteralClosedCoker31 y
    calc
      _ = D.map (p ≫ q) := congrArg D.map (onLiteralClosedCoker_comp31 s x y)
      _ = _ := D.map_comp p q

#print axioms literalCokerPerfHZeroMap_cls31
#print axioms literalCokerPerfHZeroFunctor31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
