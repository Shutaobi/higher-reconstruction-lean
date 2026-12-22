import D5ActualAffineCBHTraceMarkedUniversal
import HigherReconstruction.GKCanonical
import HigherReconstruction.GKDelete
import HigherReconstruction.FYDisk

/-! Actual affine trace/Cartan generators, canonical extending
deletion, and the closed disk moment algebra. This compares the
ordinary presentations by their real marked generators. No geometric
End identification is assumed or proved in this file. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation
open HigherReconstruction.D5Contact.Formal.GenericDoubleRoot
open Edge Vanish
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u

section Cartan
variable {R : Type u} [CommRing R]

abbrev CanonicalCartanDelete (b : Weyl.Vec R) :=
  DeleteAt ((cartanMarked b).E none)

def canonicalCartanDeleted (b : Weyl.Vec R) : Diagram b (CanonicalCartanDelete b) :=
  erase (H := cartanMarked b) (at_none (cartanMarked b))

theorem canonicalCartanDeleted_presented (b : Weyl.Vec R) :
    Presented (canonicalCartanDeleted b) :=
  deleted (at_none (cartanMarked b)) (cartanMarked_isUniversal b)
end Cartan

section DiskRead
variable {K : Type u} [Field K]

def canonicalCartanDeletedDiskEquiv (c : K) :
    CanonicalCartanDelete (Weyl.diskArc c) ≃ₐ[Base K] Disk.Quot c :=
  (canonicalCartanDeleted_presented (Weyl.diskArc c)).change
    (diagram (Disk.ideal K) (Weyl.diskArc c)) (disk_ordinary c)

theorem canonicalCartanDeletedDiskEquiv_vertex (c : K) (j : V) :
    canonicalCartanDeletedDiskEquiv c
      (out (Base K) ((cartanMarked (Weyl.diskArc c)).E none)
        ((cartanMarked (Weyl.diskArc c)).E (some j))) = vtx (Disk.ideal K) (Weyl.diskArc c) j :=
  (canonicalCartanDeleted_presented (Weyl.diskArc c)).lift_e
    (diagram (Disk.ideal K) (Weyl.diskArc c)) (disk_ordinary c).one j

theorem canonicalCartanDeletedDiskEquiv_arrow (c : K) (a : Edge) :
    canonicalCartanDeletedDiskEquiv c
      (out (Base K) ((cartanMarked (Weyl.diskArc c)).E none)
        ((cartanMarked (Weyl.diskArc c)).X a)) = arr (Disk.ideal K) (Weyl.diskArc c) a :=
  (canonicalCartanDeleted_presented (Weyl.diskArc c)).lift_a
    (diagram (Disk.ideal K) (Weyl.diskArc c)) (disk_ordinary c).one a
end DiskRead

section Trace
variable (K : Type u) [Field K] [CharZero K]

def canonicalTraceDeleted :
    Diagram (originalCBHTraceCartanRead K) (DeleteAt ((traceMarked K).E none)) :=
  erase (H := traceMarked K) (at_none (traceMarked K))

theorem canonicalTraceDeleted_presented : Presented (canonicalTraceDeleted K) :=
  deleted (at_none (traceMarked K)) (traceMarked_universal K)

theorem canonicalTraceDeleted_same_vertex : (traceMarked K).E none = traceE0 K :=
  traceMarked_extending K
end Trace

#print axioms canonicalCartanDeleted_presented
#print axioms canonicalCartanDeletedDiskEquiv_vertex
#print axioms canonicalCartanDeletedDiskEquiv_arrow
#print axioms canonicalTraceDeleted_presented
#print axioms canonicalTraceDeleted_same_vertex
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation
end
