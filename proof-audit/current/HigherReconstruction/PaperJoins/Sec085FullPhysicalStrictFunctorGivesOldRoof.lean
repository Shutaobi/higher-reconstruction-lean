import HigherReconstruction.PaperJoins.Sec085PhysicalStrictToOldRoofOnUnmodifiedEndpoints
import HigherReconstruction.PaperJoins.Sec085ActualHStarTotalOnPhysicalTableClasses
import HigherReconstruction.PaperJoins.Sec085ActualFullOldWorldHasLiteralSourceTriangles
import HigherReconstruction.DiagonalBRTVStrictConeFunctorHZeroArbitraryComp31

/-! In particular one may select per(Q) as the full dg subcategory of
genuinely perfect modules. A strict arrow out of that chosen full source
is not required to act on non-perfect modules. Its map on all H*, exactness
on the original three arrows, and its actual old dg roof are constructed
without changing endpoints or assuming anything about missing objects. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open HigherReconstruction.PointRecovery.Morita HigherReconstruction.Periodic.Cat
open DiagonalClasses (onH onH_cls exacts)
universe u v w
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1700000
variable {k : Type u} [Field k] {O : Type v} {U : Type w}
  {C : HigherReconstruction.Periodic.Cat.{u} O} {D : HigherReconstruction.Periodic.Cat.{u} U}
  [Enriched k C] [Enriched k D]
  (A : HigherReconstruction.Periodic.Cat.DG k C) (L : HigherReconstruction.Periodic.Cat.DG k D) {f : O → U}
  (g : A.chain.table.StrictConeFunctor31 L.chain.table f)
  (span : ∀ X Y, DirectSum.IsInternal (C.space k X Y))

theorem actualStrictArrowReadsEveryOwnTableRepresentedTriangle85
    (source : ∀ {X Y Z : O} {a : C.Hom X Y} {b : C.Hom Y Z} {c : C.Hom Z X}, C.Triangle a b c →
      ∃ t : A.chain.table.Test X Y Z, ∃ ht : t.represents,
        a = (A.gradeClass X Y 0 (Table.degreeZero t.f)).val ∧
        b = (A.gradeClass Y Z 0 (Table.degreeZero t.i)).val ∧
        c = (A.gradeClass Z X (0+1) (actualNativeTestConnectingClass31 t ht)).val)
    (h : DG.GenuineOldPeriodicDGRead85 L) :
    actualThreeArrowLawOfPhysicalStrictTable85 A L g span := by
  obtain ⟨_,T,E,gr,reads,tri⟩ := h.coordinates
  let e : Table.StrictConeFunctor31 L.chain.table T E.obj :=
    {map := E.arrow.f, unit := E.arrow.one, comp := E.arrow.mul}
  let G := TableHomLift31.strictConeThen31 g e
  let action := fun X Y => actualHStarTotalOfOriginalChain85 A.withRawVacantTriangles85 L
    (actualStrictDGTableLiftFromSeparateRawPresentation85 (A:=A.chain) (D:=L.chain) g) span X Y
  have row (X Y : O) (n : ℤ) (a : A.chain.table.Hom X Y n) :
      action X Y (A.gradeClass X Y n a).val =
        (gr (f X) (f Y) n (onH (G.map X Y) n a)).val := by
    calc
      _ = (L.gradeClass (f X) (f Y) n (onH (g.map X Y) n a)).val :=
        actualHStarTotalOnPhysicalTableClass85 A L g span X Y n a
      _ = (gr (f X) (f Y) n (onH (e.map (f X) (f Y)) n (onH (g.map X Y) n a))).val :=
        reads (f X) (f Y) n (onH (g.map X Y) n a)
      _ = _ := by
        apply congrArg (fun t => (gr (f X) (f Y) n t).val)
        change onH (e.map (f X) (f Y)) n (onH (g.map X Y) n a) = onH (G.map X Y) n a
        obtain ⟨z,rfl⟩ := (exacts (A.chain.table.hom X Y) n).mkQ_surjective a
        simp only [onH_cls]
        exact congrArg (fun x => (exacts (T.hom (E.obj (f X)) (E.obj (f Y))) n).mkQ x)
          (Subtype.ext rfl)
  intro X Y Z a b c ht
  obtain ⟨s,hs,ha,hb,hc⟩ := source ht
  let t := G.pushTest s
  have hrep : t.represents := actualEveryStrictDGMapPreservesRepresentedTests85 s G hs
  apply tri.mpr
  refine ⟨t,hrep,?_,?_,?_⟩
  · exact (congrArg (action X Y) ha).trans (row X Y 0 (Table.degreeZero s.f))
  · exact (congrArg (action Y Z) hb).trans (row Y Z 0 (Table.degreeZero s.i))
  · exact (congrArg (action Z X) hc).trans
      ((row Z X (0+1) (actualNativeTestConnectingClass31 s hs)).trans
        (congrArg (fun z => (gr (f Z) (f X) (0+1) z).val)
          (actualEveryStrictDGMapPreservesConnectingClass85 s G hs)))

section Full
variable (S : Table.{u,u,v} k O) (P : O → Prop) {F : Subtype P → U}
  (u : ((actualNativeTableOldWorld85 S).B.full P).chain.table.StrictConeFunctor31 L.chain.table F)

theorem actualFullCanonicalSourceRequiresNoTrianglePostulate85 (h : DG.GenuineOldPeriodicDGRead85 L) :
    actualThreeArrowLawOfPhysicalStrictTable85 ((actualNativeTableOldWorld85 S).B.full P) L u
      (actualNativeFullSubcategoryHomIsInternal85 S P) :=
  actualStrictArrowReadsEveryOwnTableRepresentedTriangle85 _ L u _
    (fun ht => actualFullOldWorldThreeArrowTestInOwnChains85 S P ht) h

def actualFullCanonicalStrictNativeMapGivesOldRoof85 (h : DG.GenuineOldPeriodicDGRead85 L) :
    DG.Roof ((actualNativeTableOldWorld85 S).B.full P) L
      (actualOldCohomFunctorOfPhysicalStrictTable85 ((actualNativeTableOldWorld85 S).B.full P) L u
        (actualNativeFullSubcategoryHomIsInternal85 S P)
        (actualFullCanonicalSourceRequiresNoTrianglePostulate85 L S P u h)) :=
  actualOldRoofOnUnmodifiedEndpointsOfPhysicalStrictTable85 _ L u _
    (actualFullCanonicalSourceRequiresNoTrianglePostulate85 L S P u h)

#print axioms actualStrictArrowReadsEveryOwnTableRepresentedTriangle85
#print axioms actualFullCanonicalSourceRequiresNoTrianglePostulate85
#print axioms actualFullCanonicalStrictNativeMapGivesOldRoof85
end Full
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
