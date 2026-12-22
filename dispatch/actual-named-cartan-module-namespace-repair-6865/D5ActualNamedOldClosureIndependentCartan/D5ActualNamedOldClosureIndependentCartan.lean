import D5ActualNamedOldClosureNativeComparison
import HROriginalKMIndependentOldRawIsoOverWire
import HROriginalKMPublishedIndependentArcOverCartan

/-! The named old chart witness gives a comparison with the actual
independently glued old projection over the original Wire and Cartan.
The verified independent old model itself supplies the same raw
witness shape; no named external model is thereby selected. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalPublishedIndependentCartan
open HROriginalKMOriginalCartanBase HROriginalKMRawWholeDenseAgreement
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMPrincipalRingScheme
universe u

def nativeD5IndependentOldActualGraphInput (K : Type u) [Field K] [CharZero K] :
    NativeD5NamedOldGraphInput K where
  carrier := independentOldRawScheme K
  ambient := independentOldRawInAmbient K
  wire := independentOldRawWireProjection K
  wire_reads := independentOldRawWireProjection_over_polynomial K
  cuts := independentOldRawClosureCandidate K
  dense := independentOldRawDense K
  dense_reads := independentOldRawDense_same_ambient K
  faithful := independentOldRawCandidateDense_faithful K

namespace NativeD5NamedOldGraphInput
variable {K : Type u} [Field K] [CharZero K] (G : NativeD5NamedOldGraphInput K)

def independentIso : independentOldRawScheme K ≅ G.carrier :=
  (nativeToIndependentOldRawIso K).symm.trans G.nativeIso

theorem independentIso_wire :
    (G.independentIso).hom ≫ G.wire = independentOldRawWireProjection K := by
  let e := nativeToIndependentOldRawIso K
  calc
    _ = e.inv ≫ ((G.nativeIso).hom ≫ G.wire) := Category.assoc _ _ _
    _ = e.inv ≫ (e.hom ≫ independentOldRawWireProjection K) :=
      congrArg (fun f => e.inv ≫ f) (G.nativeIso_wire.trans (nativeToIndependentOldRawIso_over_wire K).symm)
    _ = _ := Iso.inv_hom_id_assoc e _

theorem independentIso_ambient :
    (G.independentIso).hom ≫ G.ambient = independentOldRawInAmbient K := by
  let e := nativeToIndependentOldRawIso K
  calc
    _ = e.inv ≫ ((G.nativeIso).hom ≫ G.ambient) := Category.assoc _ _ _
    _ = e.inv ≫ (e.hom ≫ independentOldRawInAmbient K) :=
      congrArg (fun f => e.inv ≫ f) (G.nativeIso_ambient.trans (nativeToIndependentOldRawIso_ambient K).symm)
    _ = _ := Iso.inv_hom_id_assoc e _

theorem independentIso_dense :
    independentOldRawDense K ≫ (G.independentIso).hom = G.dense := by
  let e := nativeToIndependentOldRawIso K
  calc
    _ = (originalSixDenseLanding K ≫ e.hom) ≫ (e.inv ≫ (G.nativeIso).hom) :=
      congrArg (fun f => f ≫ (e.inv ≫ (G.nativeIso).hom)) (nativeToIndependentOldRawIso_dense K).symm
    _ = originalSixDenseLanding K ≫ (G.nativeIso).hom := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = _ := G.nativeIso_dense

def cartan : G.carrier ⟶ Spec (CommRingCat.of (OriginalParameters K)) :=
  G.wire ≫ exactSpecMap (originalBToSurface K)

theorem independentIso_cartan :
    (G.independentIso).hom ≫ G.cartan = independentOldRawToCartan K :=
  (Category.assoc _ _ _).symm.trans
    (congrArg (fun f => f ≫ exactSpecMap (originalBToSurface K)) G.independentIso_wire)

#print axioms nativeD5IndependentOldActualGraphInput
#print axioms independentIso_wire
#print axioms independentIso_ambient
#print axioms independentIso_dense
#print axioms independentIso_cartan
end NativeD5NamedOldGraphInput
end HigherReconstruction.D5ActualAffine
end
