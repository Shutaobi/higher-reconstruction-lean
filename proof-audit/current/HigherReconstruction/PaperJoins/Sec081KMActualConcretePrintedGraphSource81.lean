import HigherReconstruction.PaperJoins.Sec081KMActualPrintedDenseGlobalGraph81
import HigherReconstruction.PaperJoins.Sec081KarMarkedSignedSourceIso81
import D5ActualNamedOldClosureIndependentCartan

/-! The actual original KM named source, using its concrete scheme-theoretic
graph closure rather than an existential comparison input. The fixed old
source has been shown to be the closure of the independently written
printed KM dense map. Its chart ideals and faithful dense reads are those
of the actual thirty-two affine quotients. The isomorphism to the old
scheme is constructed from that graph, not supplied as a hypothesis. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.KarMarkedSourceIso81
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalKMOriginalCartanBase
universe u
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000
variable (K : Type u) [Field K] [CharZero K]

def actualKMPrintedNamedOriginalGraph : NativeD5NamedOldGraphInput K :=
  nativeD5IndependentOldActualGraphInput K

theorem actualKMPrintedNamedOriginalGraph_dense :
    (actualKMPrintedNamedOriginalGraph K).dense ≫ (actualKMPrintedNamedOriginalGraph K).ambient =
      printedKMActualDenseGraph K :=
  independentOldRaw_is_closure_of_printed_KM_graph K

/-- The old graph theorem now supplies a specific source comparison:
there are no unsolved graph/isomorphism choices in this construction.
Kar is applied on this particular KM source, in the indicated Cartan
marking, before any of the non-flat arcs is pulled back. -/
def actualKMPrintedOverWire : OverWire K :=
  let G := actualKMPrintedNamedOriginalGraph K
  { carrier := G.carrier
    wire := G.wire
    independentIso := G.independentIso
    independentIso_wire := G.independentIso_wire }

theorem actualKMPrintedOverWire_source_wire :
    (actualKMPrintedOverWire K).wire = independentOldRawWireProjection K := rfl

/-- The source is projected to the signed Cartan base by the actual
old wire projection, not by a separately specified Cartan map. -/
theorem actualKMPrintedOverWire_signed_parameter :
    readNamedParameter (actualKMPrintedOverWire K) =
      independentOldRawWireProjection K ≫ Spec.map (CommRingCat.ofHom
        ((originalBToSurface K).comp (originalKMFullAffineMomentBaseAlgEquiv K).toRingEquiv.toRingHom)) := rfl

#print axioms actualKMPrintedNamedOriginalGraph_dense
#print axioms actualKMPrintedOverWire
#print axioms actualKMPrintedOverWire_signed_parameter
end HigherReconstruction.D5ActualAffine.KarMarkedSourceIso81
end
