import HigherReconstruction.PaperJoins.Sec085ActualStrictDGToEntireOldChains
import HigherReconstruction.PaperJoins.Sec085ActualHStarFunctorForcedByGenuineChain

/- Leave the supplied Perfect source, its exact K.model(D), the two
specified actual dg endpoints, their unmodified true H* triangles,
their raw displays and the object map literally untouched. Only the
allowed, freely chosen intermediate of a Roof is used to implement a
homogeneous strict dg functor. No desired roof, F, or H* square is
supplied externally. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat
open HigherReconstruction.PointRecovery.Morita
universe u v w
set_option autoImplicit false
set_option maxRecDepth 7200
set_option maxHeartbeats 750000
variable {k : Type u} [Field k] {O : Type v} {U : Type w}
  {C : HigherReconstruction.Periodic.Cat.{u} O} {D : HigherReconstruction.Periodic.Cat.{u} U}
  [Enriched k C] [Enriched k D] {f : O → U}
  (A : DG k C) (L : DG k D) (g : A.chain.table.StrictConeFunctor31 L.chain.table f)
  (span : ∀ X Y, DirectSum.IsInternal (C.space k X Y))

abbrev actualThreeArrowLawOfPhysicalStrictTable85 : Prop :=
  actualGenuineTriangleLawOfOldChain85 A.withRawVacantTriangles85 L
    (actualStrictDGTableLiftFromSeparateRawPresentation85 (A:=A.chain) (D:=L.chain) g) span

abbrev actualOldCohomFunctorOfPhysicalStrictTable85
    (htri : actualThreeArrowLawOfPhysicalStrictTable85 A L g span) : Functor C D f :=
  actualExactHStarFunctorForcedByChain85 A.withRawVacantTriangles85 L
    (actualStrictDGTableLiftFromSeparateRawPresentation85 (A:=A.chain) (D:=L.chain) g) span htri

def actualOldRoofOnUnmodifiedEndpointsOfPhysicalStrictTable85
    (htri : actualThreeArrowLawOfPhysicalStrictTable85 A L g span) :
    DG.Roof A L (actualOldCohomFunctorOfPhysicalStrictTable85 A L g span htri) :=
  (actualOldStrictFromChainsAndOriginalTriangleLaw85 A.withRawVacantTriangles85 L
    (actualStrictDGTableLiftFromSeparateRawPresentation85 (A:=A.chain) (D:=L.chain) g)
    span htri).roof.restoreRawSource85

/-- Check the input map on the literal numerator. This is usable also
at the fixed physical regular object in every degree; the two arrows
and the cohomological action are not freely picked model markings. -/
theorem actualOldRoofNativeCycleCoefficient85
    (htri : actualThreeArrowLawOfPhysicalStrictTable85 A L g span)
    (X Y : O) (n : ℤ) (a : A.chain.Cy X Y n) :
    ∃ b : L.chain.Cy (f X) (f Y) n, b.val =
      ((g.map X Y).app n (⟨a.val,a.property.1⟩ : A.chain.raw.space k X Y n)).val ∧
      (actualOldCohomFunctorOfPhysicalStrictTable85 A L g span htri).map
        (A.cohom X Y n (A.chain.cls X Y n a)).val =
      (L.cohom (f X) (f Y) n (L.chain.cls (f X) (f Y) n b)).val := by
  let t := actualStrictDGTableLiftFromSeparateRawPresentation85 (A:=A.chain) (D:=L.chain) g
  refine ⟨t.cycles X Y n a,?_,?_⟩
  · exact actualStrictTableTotalHomMapOnSummand85 (A:=A.chain) (D:=L.chain) g X Y n
      (⟨a.val,a.property.1⟩ : A.chain.raw.space k X Y n)
  · exact actualHStarTotalOnClass85 A.withRawVacantTriangles85 L t span X Y n (A.chain.cls X Y n a)

#print axioms actualOldRoofOnUnmodifiedEndpointsOfPhysicalStrictTable85
#print axioms actualOldRoofNativeCycleCoefficient85
end HigherReconstruction.Periodic.Cat
end