import HigherReconstruction.HR67SameFOriginalReducedClosedFibreGluedToOrdinaryMono
import HigherReconstruction.HR67SameFClosedFibreChartReductionUniversal
import HigherReconstruction.HR67SameFReducedTestOpenSections

/-! The comparison of the glued scheme with the original ordinary F
has the scheme-level reduction universal property for reduced tests,
expressed by reduced open section rings. The cover used to construct
the lift is exactly the pullback of the original ordinary cover. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeBaseChangeAtlas
universe u
variable {X Y : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R)

private abbrev nativeSameFOriginalReductionTestCover (g : Y ⟶ nativeSameFOriginalClosedFibre f) :
    Scheme.OpenCover.{0} Y :=
  (nativeSameFOriginalClosedFibreOpenCover f).pullback₁ g

private def nativeSameFOriginalReductionFactorPatch (hY : nativeSameFReducedTestOpenSections Y)
    (g : Y ⟶ nativeSameFOriginalClosedFibre f) (a : Fin (nativeSameFFiniteAffineSize X)) :
    (nativeSameFOriginalReductionTestCover f g).X a ⟶ nativeSameFOriginalReducedClosedFibreGlued f := by
  let C := nativeSameFOriginalReductionTestCover f g
  let u := C.f a
  letI : IsOpenImmersion u := inferInstance
  letI : _root_.IsReduced (Γ(C.X a, ⊤)) :=
    nativeSameFReducedTestOpenSections_openSource_globalSections u hY
  let v := (nativeSameFOriginalClosedFibreOpenCover f).pullbackHom g a
  exact nativeSameFClosedFibreChartReductionFactor f (nativeSameFFiniteAffineOpen X a) v ≫
    nativeSameFOriginalReducedClosedFibreGluedChartIncl f a

private theorem nativeSameFOriginalReductionFactorPatch_reads (hY : nativeSameFReducedTestOpenSections Y)
    (g : Y ⟶ nativeSameFOriginalClosedFibre f) (a : Fin (nativeSameFFiniteAffineSize X)) :
    nativeSameFOriginalReductionFactorPatch f hY g a ≫ nativeSameFOriginalReducedClosedFibreGluedToOrdinary f =
      (nativeSameFOriginalReductionTestCover f g).f a ≫ g := by
  let C := nativeSameFOriginalReductionTestCover f g
  let O := nativeSameFOriginalClosedFibreOpenCover f
  let u := C.f a
  letI : IsOpenImmersion u := inferInstance
  letI : _root_.IsReduced (Γ(C.X a, ⊤)) :=
    nativeSameFReducedTestOpenSections_openSource_globalSections u hY
  let v := O.pullbackHom g a
  let m := nativeSameFClosedFibreChartReductionFactor f (nativeSameFFiniteAffineOpen X a) v
  let r := nativeSameFOriginalReducedClosedFibrePairVertex_toOrdinary f a
  let o := nativeBaseChangeChartIncl (nativeSameFOriginalClosedFibreAtlasData f) a
  let j := nativeSameFOriginalReducedClosedFibreGluedChartIncl f a
  let i := nativeSameFOriginalReducedClosedFibreGluedToOrdinary f
  have hji : j ≫ i = r ≫ o := nativeSameFOriginalReducedClosedFibreGluedToOrdinary_reads f a
  have hm : m ≫ r = v := nativeSameFClosedFibreChartReductionFactor_reads f (nativeSameFFiniteAffineOpen X a) v
  have hu : u ≫ g = v ≫ o := (O.pullbackHom_map g a).symm
  change (m ≫ j) ≫ i = u ≫ g
  calc
    _ = (m ≫ r) ≫ o := by rw [Category.assoc, hji, ← Category.assoc]
    _ = v ≫ o := congrArg (fun k => k ≫ o) hm
    _ = _ := hu.symm

private theorem nativeSameFOriginalReductionFactorPatch_compatible (hY : nativeSameFReducedTestOpenSections Y)
    (g : Y ⟶ nativeSameFOriginalClosedFibre f) (a b : Fin (nativeSameFFiniteAffineSize X)) :
    pullback.fst ((nativeSameFOriginalReductionTestCover f g).f a) ((nativeSameFOriginalReductionTestCover f g).f b) ≫
      nativeSameFOriginalReductionFactorPatch f hY g a =
    pullback.snd ((nativeSameFOriginalReductionTestCover f g).f a) ((nativeSameFOriginalReductionTestCover f g).f b) ≫
      nativeSameFOriginalReductionFactorPatch f hY g b := by
  let C := nativeSameFOriginalReductionTestCover f g
  let i := nativeSameFOriginalReducedClosedFibreGluedToOrdinary f
  let p := pullback.fst (C.f a) (C.f b)
  let q := pullback.snd (C.f a) (C.f b)
  let m := nativeSameFOriginalReductionFactorPatch f hY g a
  let n := nativeSameFOriginalReductionFactorPatch f hY g b
  letI : Mono i := nativeSameFOriginalReducedClosedFibreGluedToOrdinary_mono f
  have hm : m ≫ i = C.f a ≫ g := nativeSameFOriginalReductionFactorPatch_reads f hY g a
  have hn : n ≫ i = C.f b ≫ g := nativeSameFOriginalReductionFactorPatch_reads f hY g b
  have h : p ≫ C.f a = q ≫ C.f b := pullback.condition
  change p ≫ m = q ≫ n
  apply (cancel_mono i).mp
  calc
    (p ≫ m) ≫ i = (p ≫ C.f a) ≫ g := by rw [Category.assoc, hm, ← Category.assoc]
    _ = (q ≫ C.f b) ≫ g := congrArg (fun k => k ≫ g) h
    _ = (q ≫ n) ≫ i := by
      symm
      rw [Category.assoc, hn, ← Category.assoc]

def nativeSameFOriginalReducedClosedFibreGluedFactor (hY : nativeSameFReducedTestOpenSections Y)
    (g : Y ⟶ nativeSameFOriginalClosedFibre f) :
    Y ⟶ nativeSameFOriginalReducedClosedFibreGlued f :=
  (nativeSameFOriginalReductionTestCover f g).glueMorphisms
    (nativeSameFOriginalReductionFactorPatch f hY g)
    (nativeSameFOriginalReductionFactorPatch_compatible f hY g)

private theorem nativeSameFOriginalReducedClosedFibreGluedFactor_onChart
    (hY : nativeSameFReducedTestOpenSections Y) (g : Y ⟶ nativeSameFOriginalClosedFibre f)
    (a : Fin (nativeSameFFiniteAffineSize X)) :
    (nativeSameFOriginalReductionTestCover f g).f a ≫
      nativeSameFOriginalReducedClosedFibreGluedFactor f hY g =
    nativeSameFOriginalReductionFactorPatch f hY g a :=
  (nativeSameFOriginalReductionTestCover f g).ι_glueMorphisms
    (nativeSameFOriginalReductionFactorPatch f hY g)
    (nativeSameFOriginalReductionFactorPatch_compatible f hY g) a

theorem nativeSameFOriginalReducedClosedFibreGluedFactor_reads
    (hY : nativeSameFReducedTestOpenSections Y) (g : Y ⟶ nativeSameFOriginalClosedFibre f) :
    nativeSameFOriginalReducedClosedFibreGluedFactor f hY g ≫
      nativeSameFOriginalReducedClosedFibreGluedToOrdinary f = g := by
  apply (nativeSameFOriginalReductionTestCover f g).hom_ext
  intro a
  rw [← Category.assoc, nativeSameFOriginalReducedClosedFibreGluedFactor_onChart f hY g a]
  exact nativeSameFOriginalReductionFactorPatch_reads f hY g a

theorem nativeSameFOriginalReducedClosedFibreGlued_existsUnique
    (hY : nativeSameFReducedTestOpenSections Y) (g : Y ⟶ nativeSameFOriginalClosedFibre f) :
    ∃! k : Y ⟶ nativeSameFOriginalReducedClosedFibreGlued f,
      k ≫ nativeSameFOriginalReducedClosedFibreGluedToOrdinary f = g := by
  let i := nativeSameFOriginalReducedClosedFibreGluedToOrdinary f
  letI : Mono i := nativeSameFOriginalReducedClosedFibreGluedToOrdinary_mono f
  have h : nativeSameFOriginalReducedClosedFibreGluedFactor f hY g ≫ i = g :=
    nativeSameFOriginalReducedClosedFibreGluedFactor_reads f hY g
  exact ⟨nativeSameFOriginalReducedClosedFibreGluedFactor f hY g, h,
    fun k hk => (cancel_mono i).mp (hk.trans h.symm)⟩

#print axioms nativeSameFOriginalReducedClosedFibreGluedFactor_reads
#print axioms nativeSameFOriginalReducedClosedFibreGlued_existsUnique
end HigherReconstruction.D5ActualAffine
end
