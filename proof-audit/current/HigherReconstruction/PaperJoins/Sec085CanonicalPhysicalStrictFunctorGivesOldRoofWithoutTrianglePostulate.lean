import HigherReconstruction.PaperJoins.Sec085GenuineOldPeriodicDGCoordinateRead
import HigherReconstruction.PaperJoins.Sec085CanonicalOldWorldNativeIncomingInverseAndGradeReads
import HigherReconstruction.PaperJoins.Sec085ActualHStarTotalOnPhysicalTableClasses
import HigherReconstruction.PaperJoins.Sec085EveryStrictDGFunctorPreservesActualRepresentedTests
import HigherReconstruction.PaperJoins.Sec085PhysicalStrictToOldRoofOnUnmodifiedEndpoints
import HigherReconstruction.DiagonalBRTVStrictConeFunctorHZeroArbitraryComp31

/-! No supplied triangle-preservation law. Start from an actual canonical
source World of a table S and a strict dg arrow from its original raw
coordinates to an *arbitrary genuine* target read. Push the literal source
cone through the canonical inverse and the target embedding, never the
inverse of a general embedding. Read back f, i and the signed connecting
class. Source and target in the final Roof remain entirely unmodified. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open HigherReconstruction.PointRecovery.Morita HigherReconstruction.Periodic.Cat
open DiagonalClasses (onH onH_cls exacts cls)
universe u v w
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
variable {k : Type u} [Field k] {O : Type v} {U : Type w}
  (S : Table.{u,u,v} k O) {D : HigherReconstruction.Periodic.Cat.{u} U} [Enriched k D]
  (L : HigherReconstruction.Periodic.Cat.DG k D) {f : O → U}
  (g : (actualNativeTableOldWorld85 S).B.chain.table.StrictConeFunctor31 L.chain.table f)

theorem actualCanonicalSourceStrictFunctorRequiresNoTrianglePostulate85
    (h : DG.GenuineOldPeriodicDGRead85 L) :
    actualThreeArrowLawOfPhysicalStrictTable85 (actualNativeTableOldWorld85 S).B L g
      (actualNativeOldWorldCohomologicalHomIsInternal85 S) := by
  obtain ⟨Y₀,T,E,gr,reads,tri⟩ := h.coordinates
  let A := (actualNativeTableOldWorld85 S).B
  let j := actualNativeTableOldWorldWrite85 S
  let e : Table.StrictConeFunctor31 L.chain.table T E.obj :=
    { map := E.arrow.f, unit := E.arrow.one, comp := E.arrow.mul }
  let G := TableHomLift31.strictConeThen31 (TableHomLift31.strictConeThen31 j g) e
  let span := actualNativeOldWorldCohomologicalHomIsInternal85 S
  let action := fun X Y => actualHStarTotalOfOriginalChain85 A.withRawVacantTriangles85 L
    (actualStrictDGTableLiftFromSeparateRawPresentation85 (A:=A.chain) (D:=L.chain) g) span X Y
  have row (X Y : O) (n : ℤ) (a : S.Hom X Y n) :
      action X Y (actualNativeTestPeriodicGrade31 S X Y n a).val =
        (gr (f X) (f Y) n (onH (G.map X Y) n a)).val := by
    let a' := onH (j.map X Y) n a
    calc
      _ = action X Y (A.gradeClass X Y n a').val :=
        congrArg (action X Y) (actualCanonicalOldWriteCohomGradeRead85 S X Y n a).symm
      _ = (L.gradeClass (f X) (f Y) n (onH (g.map X Y) n a')).val :=
        actualHStarTotalOnPhysicalTableClass85 A L g span X Y n a'
      _ = (gr (f X) (f Y) n (onH (e.map (f X) (f Y)) n (onH (g.map X Y) n a'))).val :=
        reads (f X) (f Y) n (onH (g.map X Y) n a')
      _ = _ := by
        apply congrArg (fun t => (gr (f X) (f Y) n t).val)
        change onH (e.map (f X) (f Y)) n (onH (g.map X Y) n (onH (j.map X Y) n a)) =
          onH (G.map X Y) n a
        obtain ⟨z,rfl⟩ := (exacts (S.hom X Y) n).mkQ_surjective a
        simp only [onH_cls]
        exact congrArg (cls (T.hom (E.obj (f X)) (E.obj (f Y))) n) (Subtype.ext rfl)
  intro X Y Z a b c ht
  obtain ⟨s,hs,ha,hb,hc⟩ := ht.dist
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

def actualCanonicalPhysicalStrictNativeMapGivesOldRoof85
    (h : DG.GenuineOldPeriodicDGRead85 L) :
    DG.Roof (actualNativeTableOldWorld85 S).B L
      (actualOldCohomFunctorOfPhysicalStrictTable85 (actualNativeTableOldWorld85 S).B L g
        (actualNativeOldWorldCohomologicalHomIsInternal85 S)
        (actualCanonicalSourceStrictFunctorRequiresNoTrianglePostulate85 S L g h)) :=
  actualOldRoofOnUnmodifiedEndpointsOfPhysicalStrictTable85 (actualNativeTableOldWorld85 S).B L g
    (actualNativeOldWorldCohomologicalHomIsInternal85 S)
    (actualCanonicalSourceStrictFunctorRequiresNoTrianglePostulate85 S L g h)

#print axioms actualCanonicalSourceStrictFunctorRequiresNoTrianglePostulate85
#print axioms actualCanonicalPhysicalStrictNativeMapGivesOldRoof85
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
