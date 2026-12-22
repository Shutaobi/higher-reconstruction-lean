import HigherReconstruction.D5GeoCompletedChartCorners
import D5ActualMarkedSpecializationCompareTargets

/-! The old marked tensor and the other genuine time cut are distinct
targets; only the common completed kernel identifies them. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.Pointed
open Cech
open scoped TensorProduct
universe u
variable {R S U Γ A Δ : Type u} [CommRing R] [CommRing S] [CommRing U]
  [Ring Γ] [Algebra U Γ] [Algebra U S] [Ring A] [Algebra R A]
  [Ring Δ] [Algebra S Δ]
  {f : Time.FibreMap R S} {ins : Γ →+* A}
  (p : Pointed U f ins) (q : Time.MarkedSpecialization (Γ := A) (Δ := Δ) f)

def compareCentralTarget : (S ⊗[U] Γ) ≃ₐ[S] Δ :=
  p.reduction.sameTimeTargetAlgEquiv q

theorem compareCentralTarget_original (x : Γ) :
    p.compareCentralTarget q ((1 : S) ⊗ₜ[U] x) = q.red (ins x) := by
  change p.reduction.sameTimeTargetAlgEquiv q ((1 : S) ⊗ₜ[U] x) = q.red (ins x)
  rw [← p.original x, p.reduction.sameTimeTargetAlgEquiv_red q]

theorem compareCentralTarget_original_symm (x : Γ) :
    (p.compareCentralTarget q).symm (q.red (ins x)) = (1 : S) ⊗ₜ[U] x :=
  (p.reduction.sameTimeTargetAlgEquiv_symm_red q (ins x)).trans (p.original x)

#print axioms compareCentralTarget
#print axioms compareCentralTarget_original
#print axioms compareCentralTarget_original_symm
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.Pointed
end
