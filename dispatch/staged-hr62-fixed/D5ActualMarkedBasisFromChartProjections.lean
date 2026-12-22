import D5ActualMarkedScalarBasisOfPrincipalAtlas
import D5ActualLocalizedScalarMapMarked
import D5ActualAtlasFiniteIntersectionRingLocalization

/-! Chart scalar projections give the entire actual principal marked
basis. The denominator is the original element transported by the
actual chart Γ-isomorphism, and scalar maps are localized by the actual
restriction of the same T. No arbitrary denominators or O are chosen. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v
variable {X : Scheme.{u}} {T : X.Modules} {I : Type v} {A : I → CommRingCat.{u}}
variable (κ : ∀ i : I, Spec (A i) ⟶ X) [∀ i : I, IsOpenImmersion (κ i)]

abbrev nativeActualAtlasBasicPowers (b : Σ i : I, A i) :
    Submonoid (X.presheaf.obj (op (κ b.1).opensRange)) :=
  Submonoid.powers ((nativeActualChartRingIso (κ b.1)).inv b.2)

theorem nativeActualAtlasBasic_ringLocalizes (b : Σ i : I, A i) :
    NativeActualRingLocalizes (κ b.1).opensRange (nativeActualAtlasBasicOpen κ b)
      (nativeActualChartBasicOpen_le (κ b.1) b.2) (nativeActualAtlasBasicPowers κ b) :=
  nativeActualPrincipalOpenRing_localizes (κ b.1) (nativeActualAtlasBasicOpen κ b) b.2
    (nativeActualChartBasicOpen_le (κ b.1) b.2) (nativeActualChartBasicOpen_preimage (κ b.1) b.2)

def NativeActualMarkedScalarBasis.fromActualChartProjections
    (cover : (⨆ i : I, (κ i).opensRange) = ⊤)
    (j : nativeStructureModule X ⟶ T) (e : End T)
    (p : ∀ i : I, chartSections (κ i).opensRange T →ₗ[X.presheaf.obj (op (κ i).opensRange)]
      X.presheaf.obj (op (κ i).opensRange))
    (splitOne : ∀ i : I, p i (j.val.app (op (κ i).opensRange) (1 : chartRing (κ i).opensRange)) = 1)
    (mark : ∀ (i : I) (x : chartSections (κ i).opensRange T),
      j.val.app (op (κ i).opensRange) (p i x) = evalLinear (κ i).opensRange T e x)
    (modLoc : ∀ b : Σ i : I, A i, NativeActualModuleLocalizes (κ b.1).opensRange
      (nativeActualAtlasBasicOpen κ b) (nativeActualChartBasicOpen_le (κ b.1) b.2) T
      (nativeActualAtlasBasicPowers κ b)) :
    NativeActualMarkedScalarBasis (Σ i : I, A i) j e := by
  let on (b : Σ i : I, A i) := nativeActualScalarMap_localize T (κ b.1).opensRange
    (nativeActualAtlasBasicOpen κ b) (nativeActualChartBasicOpen_le (κ b.1) b.2)
    (nativeActualAtlasBasicPowers κ b) (nativeActualAtlasBasic_ringLocalizes κ b) (modLoc b) (p b.1)
  refine NativeActualMarkedScalarBasis.ofPrincipalAtlas κ cover j e on ?_ ?_
  · intro b a
    exact nativeActualScalarMap_localize_split (κ b.1).opensRange (nativeActualAtlasBasicOpen κ b)
      (nativeActualChartBasicOpen_le (κ b.1) b.2) (nativeActualAtlasBasicPowers κ b)
      (nativeActualAtlasBasic_ringLocalizes κ b) (modLoc b) j (p b.1) (splitOne b.1) a
  · intro b x
    exact nativeActualScalarMap_localize_mark (κ b.1).opensRange (nativeActualAtlasBasicOpen κ b)
      (nativeActualChartBasicOpen_le (κ b.1) b.2) (nativeActualAtlasBasicPowers κ b)
      (nativeActualAtlasBasic_ringLocalizes κ b) (modLoc b) j (p b.1) e (mark b.1) x

#print axioms nativeActualAtlasBasic_ringLocalizes
#print axioms NativeActualMarkedScalarBasis.fromActualChartProjections
end HigherReconstruction.D5ActualAffine
end
