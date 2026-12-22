import HigherReconstruction.D5GeoCompletedChartRankFrame
import HigherReconstruction.D5GeoCompletedChartCorners
import HigherReconstruction.GHNonfree

/-! The same finite-frame proof applies on the actual End algebra
after the two identifications. The central basic frame is on the
given marked original section, not another chosen target frame. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.Pointed
open Cech
open Moment.Transfer
open scoped TensorProduct
universe u
variable {R S U Γ A : Type u} [CommRing R] [IsLocalRing R] [CommRing S] [CommRing U]
    [Ring Γ] [Ring A] [Algebra R A] [Algebra U S] [Algebra U Γ]
variable {f : Time.FibreMap R S} {ins : Γ →+* A}

theorem mckay_of_actual_centralBasic [Module.Finite R A] (p : Pointed U f ins)
    (ht : f.t ∈ IsLocalRing.maximalIdeal R)
    (v : Option Moment.V → Γ) (idem : ∀ j, v j * v j = v j)
    (basic : Summands.Basic (fun j => (1 : S) ⊗ₜ[U] v j)) :
    Restriction.McKay (ins ∘ v) := by
  have read : p.reduction.red ∘ (ins ∘ v) = fun j => (1 : S) ⊗ₜ[U] v j :=
    funext (fun j => p.original (v j))
  refine ⟨?_, finite_frame ht p.reduction.red p.reduction.kernel (ins ∘ v)
    (fun j => (1 : S) ⊗ₜ[U] v j) basic read⟩
  intro j
  change ins (v j) * ins (v j) = ins (v j)
  rw [← map_mul, idem]

#print axioms mckay_of_actual_centralBasic
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.Pointed
end
