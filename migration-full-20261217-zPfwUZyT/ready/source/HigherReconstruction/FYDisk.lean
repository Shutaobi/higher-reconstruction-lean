import HigherReconstruction.FYEquiv
import HigherReconstruction.FYTransport
import HigherReconstruction.FYBase
import HigherReconstruction.FXUniversal
import HigherReconstruction.FSFinite
import HigherReconstruction.FWFinite
import HigherReconstruction.FRBase

/-!
# The literal closed D₅ algebra on the disk has the ordinary finite presentation
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Edge Disk GenericDoubleRoot Singular Affine
open scoped TensorProduct
attribute [local instance] Disk.Ordered.scalars
universe u
variable {K : Type u} [Field K] {c : K}
set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 2100000

variable {R : Type u} [CommRing R] {I : Ideal R} {b : Weyl.Vec R}

theorem ordinary [IsNoetherianRing R] [IsLocalRing R] [IsAdicComplete I R]
    (hne : I ≠ ⊤) (hb : ∀ i, b i ∈ I) : Presented (diagram I b) := by
  have p := Polynomial.presented b
  letI := Length.finite p
  letI := complete_finite (Polynomial.RingAt b) I hne
  exact p.transport (diagram I b) (p.equiv hb)
    (p.toSeries_e I) (p.toSeries_a I) (full_diagram _ _)

theorem disk_ordinary (c : K) : Presented (diagram (ideal K) (Weyl.diskArc c)) := by
  letI := disk_adic K
  letI : IsNoetherianRing (Base K) := disk_noetherian
  exact ordinary (disk_proper K) (low_arc c)

theorem disk_finite (c : K) : Module.Finite (Base K) (Disk.Quot c) :=
  Length.finite (disk_ordinary c)

def disk_change (c : K) (F : Type u) [CommRing F] [Algebra (Base K) F] :
    Diagram (fun i => algebraMap (Base K) F (Weyl.diskArc c i))
      (F ⊗[Base K] Disk.Quot c) :=
  specialize (fun _ => rfl) (diagram (ideal K) (Weyl.diskArc c))

theorem disk_change_presented (c : K) (F : Type u) [CommRing F] [Algebra (Base K) F] :
    Presented (disk_change c F) :=
  (disk_ordinary c).specialized (fun _ => rfl)

#print axioms ordinary
#print axioms disk_ordinary
#print axioms disk_finite
#print axioms disk_change_presented
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

