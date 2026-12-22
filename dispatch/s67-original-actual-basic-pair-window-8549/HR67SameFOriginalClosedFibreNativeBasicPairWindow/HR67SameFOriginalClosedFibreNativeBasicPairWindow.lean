import HigherReconstruction.HR67SameFOriginalClosedFibreNativePairWindow
import D5ActualAtlasFiniteAffineIntersections
import D5ActualAtlasChartPrincipalBasis

/-! The actual basic window of the left old chart maps into the
same ordinary pair whenever it is contained in the right chart.
Its affine presentation is the original principal open iso; it is
not another input and it need not be the whole overlap. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeBaseChangeAtlas
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R)
  (i b : Fin (nativeSameFFiniteAffineSize X)) (a : nativeSameFFiniteAffineRing X i)

abbrev nativeSameFOriginalClosedFibreBasicPairWindow : X.Opens :=
  letI := nativeSameFFiniteAffineOldIncl_open X i
  nativeActualChartBasicOpen (nativeSameFFiniteAffineOldIncl X i) a

private theorem nativeSameFOriginalClosedFibreBasicPairWindow_le :
    nativeSameFOriginalClosedFibreBasicPairWindow i a ≤ nativeSameFFiniteAffineOpen X i := by
  letI := nativeSameFFiniteAffineOldIncl_open X i
  exact nativeActualChartBasicOpen_le (nativeSameFFiniteAffineOldIncl X i) a

private def nativeSameFOriginalClosedFibreBasicPairWindow_iso :
    Spec (CommRingCat.of (Localization.Away a)) ≅ (nativeSameFOriginalClosedFibreBasicPairWindow i a : Scheme) := by
  let j := nativeSameFFiniteAffineOldIncl X i
  letI : IsOpenImmersion j := nativeSameFFiniteAffineOldIncl_open X i
  exact nativeActualPrincipalOpenIso j (nativeSameFOriginalClosedFibreBasicPairWindow i a) a
    (nativeActualChartBasicOpen_le j a) (nativeActualChartBasicOpen_preimage j a)

variable (hb : nativeSameFOriginalClosedFibreBasicPairWindow i a ≤ nativeSameFFiniteAffineOpen X b)

def nativeSameFOriginalClosedFibreBasicWindow_toPair :
    nativeSameFOriginalClosedFibreAffineWindow f (nativeSameFOriginalClosedFibreBasicPairWindow i a) ⟶
      newPair (nativeSameFOriginalClosedFibreAtlasData f) i b :=
  nativeSameFOriginalClosedFibreWindow_toPair f _ i b (nativeSameFOriginalClosedFibreBasicPairWindow_le i a) hb
    (nativeSameFOriginalClosedFibreBasicPairWindow_iso i a)

theorem nativeSameFOriginalClosedFibreBasicWindow_toPair_left :
    nativeSameFOriginalClosedFibreBasicWindow_toPair f i b a hb ≫
        newPairLeft (nativeSameFOriginalClosedFibreAtlasData f) i b =
      nativeSameFOriginalClosedFibreWindowLeg f _ i (nativeSameFOriginalClosedFibreBasicPairWindow_le i a) :=
  nativeSameFOriginalClosedFibreWindow_toPair_left f _ i b (nativeSameFOriginalClosedFibreBasicPairWindow_le i a) hb
    (nativeSameFOriginalClosedFibreBasicPairWindow_iso i a)

theorem nativeSameFOriginalClosedFibreBasicWindow_toPair_right :
    nativeSameFOriginalClosedFibreBasicWindow_toPair f i b a hb ≫
        newPairRight (nativeSameFOriginalClosedFibreAtlasData f) i b =
      nativeSameFOriginalClosedFibreWindowLeg f _ b hb :=
  nativeSameFOriginalClosedFibreWindow_toPair_right f _ i b (nativeSameFOriginalClosedFibreBasicPairWindow_le i a) hb
    (nativeSameFOriginalClosedFibreBasicPairWindow_iso i a)

#print axioms nativeSameFOriginalClosedFibreBasicWindow_toPair_left
#print axioms nativeSameFOriginalClosedFibreBasicWindow_toPair_right
end HigherReconstruction.D5ActualAffine
end
