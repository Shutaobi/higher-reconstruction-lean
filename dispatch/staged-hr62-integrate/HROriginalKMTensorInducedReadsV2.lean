import HROriginalKMTensorPrincipalTransport

open scoped TensorProduct
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTensorInducedReads

open HROriginalKMTensorUniversalTools HROriginalKMTensorPrincipalTransport HROriginalKMTensorPrincipalDirect
universe u
variable (R S E F : Type u) [CommRing R] [CommRing S] [CommRing E] [CommRing F]
variable [Algebra R S] [Algebra R E] [Algebra R F]
variable (b : E →+* F) (h : b.comp (algebraMap R E) = algebraMap R F)

theorem tensorInduced_map_reads_left (z : S) :
    tensorInduced_map R S E F b h (tensorLeftRing R S E z) = tensorLeftRing R S F z :=
  baseChangeRingMap_left b h z

theorem tensorInduced_map_reads_right (z : E) :
    tensorInduced_map R S E F b h (tensorRightRing R S E z) = tensorRightRing R S F (b z) :=
  baseChangeRingMap_right b h z

#print axioms tensorInduced_map_reads_left
#print axioms tensorInduced_map_reads_right

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTensorInducedReads
