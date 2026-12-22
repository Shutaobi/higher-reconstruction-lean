import HROriginalKMClosedFibreCechActualPairTest

/-! The signed degree-one relation tested on actual native triple
intersections via compatible affine triples of arrows. Since those
intersections are affine (the independent finite principal product
certificate), this is the usual triple Čech condition. No arbitrary
test charts are inserted into the cover itself. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre HROriginalKMClosedAdjacentVPair
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

structure PublishedClosedFibreAffineCocycle (z : ActualClosedFibreCechOne K c i hi) : Prop where
  vv : ∀ (a b d : Fin 5) (hab : a<b) (hbd : b<d) {A : CommRingCat.{u}}
    (α : Spec A ⟶ publishedCompletedNamedFibreChart K c i hi (residue c) (some a))
    (β : Spec A ⟶ publishedCompletedNamedFibreChart K c i hi (residue c) (some b))
    (δ : Spec A ⟶ publishedCompletedNamedFibreChart K c i hi (residue c) (some d))
    (e : α ≫ publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some a) =
      β ≫ publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some b))
    (g : β ≫ publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some b) =
      δ ≫ publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some d)),
    publishedClosedFibrePairTestRead K c i hi α β e (z.vv a b hab) +
      publishedClosedFibrePairTestRead K c i hi β δ g (z.vv b d hbd) =
      publishedClosedFibrePairTestRead K c i hi α δ (e.trans g) (z.vv a d (lt_trans hab hbd))
  toSixth : ∀ (a b : Fin 5) (hab : a<b) {A : CommRingCat.{u}}
    (α : Spec A ⟶ publishedCompletedNamedFibreChart K c i hi (residue c) (some a))
    (β : Spec A ⟶ publishedCompletedNamedFibreChart K c i hi (residue c) (some b))
    (σ : Spec A ⟶ publishedCompletedNamedFibreChart K c i hi (residue c) none)
    (e : α ≫ publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some a) =
      β ≫ publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some b))
    (g : β ≫ publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some b) =
      σ ≫ publishedCompletedNamedFibreChartIncl K c i hi (residue c) none),
    publishedClosedFibrePairTestRead K c i hi α β e (z.vv a b hab) +
      publishedClosedFibrePairTestRead K c i hi β σ g (z.sixth b) =
      publishedClosedFibrePairTestRead K c i hi α σ (e.trans g) (z.sixth a)

#print axioms PublishedClosedFibreAffineCocycle
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
