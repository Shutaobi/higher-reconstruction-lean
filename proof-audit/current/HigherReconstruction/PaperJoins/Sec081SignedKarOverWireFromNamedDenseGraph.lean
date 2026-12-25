import HigherReconstruction.PaperJoins.Sec081KarMarkedSignedSourceIso81
import D5ActualNamedOldClosureIndependentCartan

/-! Bind the independent-resolution transport to the very geometric comparison
proved from a named dense graph, its affine readings and faithful closed charts.
No separate assumption identifying the two completed/old schemes is used. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.KarMarkedSourceIso81
open AlgebraicGeometry CategoryTheory
universe u
variable {K : Type u} [Field K] [CharZero K]

def overWireFromActualNamedOldGraph (G : NativeD5NamedOldGraphInput K) : OverWire K where
  carrier := G.carrier
  wire := G.wire
  independentIso := G.independentIso
  independentIso_wire := G.independentIso_wire

theorem overWireFromActualNamedOldGraph_transport
    (G : NativeD5NamedOldGraphInput K) (U : G.carrier.Modules) :
    transportedBundle (overWireFromActualNamedOldGraph G) U =
      (nativeActualBundleTransportAlongIso G.independentIso).obj U := rfl

#print axioms overWireFromActualNamedOldGraph
#print axioms overWireFromActualNamedOldGraph_transport
end HigherReconstruction.D5ActualAffine.KarMarkedSourceIso81
end
