import D5ActualKMChainSimpleWallWireCartan
import D5ActualKMChainSimpleWallLineContraction
import HROriginalKMSpecSurjectionMono

/-! The actual simple-wall Wire point embeds, because its Cartan
read is the exact quotient, not merely a map with the same zeros. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMOriginalCartanBase
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMSpecSurjectionMono
universe u
variable (K : Type u) [Field K] (j : Fin 4)

theorem actualKMChainSimpleWallWirePoint_surjective :
    Function.Surjective (actualKMChainSimpleWallWirePointRead K j) := by
  intro b
  have hq : Function.Surjective (actualKMChainSimpleWallRead K j) := Ideal.Quotient.mk_surjective
  obtain ⟨a, ha⟩ := hq b
  exact ⟨originalBToSurface K a, (DFunLike.congr_fun (actualKMChainSimpleWallWirePointRead_Cartan K j) a).trans ha⟩

theorem actualKMChainSimpleWallPointToWire_mono :
    Mono (actualKMChainSimpleWallPointToWire K j) := by
  let f : CommRingCat.of (HROriginalWireBase.Surface K) ⟶
      CommRingCat.of (ActualKMChainSimpleWallBase K j) :=
    CommRingCat.ofHom (actualKMChainSimpleWallWirePointRead K j)
  change Mono (Spec.map f)
  exact nativeSpec_surjection_mono f (actualKMChainSimpleWallWirePoint_surjective K j)

#print axioms actualKMChainSimpleWallWirePoint_surjective
#print axioms actualKMChainSimpleWallPointToWire_mono
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
