import HigherReconstruction.HAFlat
import HigherReconstruction.GLTriple
import HigherReconstruction.D5GeoPullback

/-!
# Regularity on the actual positive cochains, not an assumption on the global sections
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
open GenericDoubleRoot Affine Singular
open scoped TensorProduct
universe u
variable {K : Type u} [Field K] [CharZero K] {c : K}
set_option synthInstance.maxHeartbeats 850000
set_option maxHeartbeats 2200000



abbrev τ (c : K) : Surface c :=
  Ideal.Quotient.mk (Affine.equation c) (MvPolynomial.C (PowerSeries.X : Base K))

theorem τ_eq (c : K) : algebraMap (Surface c) (Local.BaseRing c) (τ c) = Local.time c := by
  rw [τ,algebra_map,morphism_disk,Section.axis_X]

variable [Algebra (Cartan K) (Base K)] (N : Type u) [AddCommGroup N] [Module (Cartan K) N]
    [Module (Surface c) (Base K ⊗[Cartan K] N)]

/-- Coherence of the two scalar actions on each positive cochain group.
This is the value at X of the usual scalar tower. -/
def Aligned (c : K) (N : Type u) [AddCommGroup N] [Module (Cartan K) N]
    [Module (Surface c) (Base K ⊗[Cartan K] N)] : Prop :=
  ∀ z : Base K ⊗[Cartan K] N, τ c • z = (PowerSeries.X : Base K) • z

omit [CharZero K] in
theorem align [IsScalarTower (Base K) (Surface c) (Base K ⊗[Cartan K] N)] :
    Aligned c N := fun z =>
  IsScalarTower.algebraMap_smul (Surface c) (PowerSeries.X : Base K) z

theorem slots [Module.Flat (Cartan K) N] (h : Aligned c N) :
    Regular (Local.time c) (Local.BaseRing c ⊗[Surface c] (Base K ⊗[Cartan K] N)) := by
  letI := Affine.flat c
  rw [←τ_eq]
  apply completed
  intro x y e
  apply extended (B:=Cartan K) (A:=N) (PowerSeries.X : Base K) (fun _ _ e =>
    mul_left_cancel₀ PowerSeries.X_ne_zero e)
  change (PowerSeries.X : Base K) • x = (PowerSeries.X : Base K) • y
  rw [←h,←h]
  exact e

#print axioms τ_eq
#print axioms align
#print axioms slots

end HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time

