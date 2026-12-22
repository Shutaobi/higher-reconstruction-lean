import HigherReconstruction.PaperJoins.Sec081D5OriginalCechSourceColumn
-- Append to the strictly checked source-column module, or prepend its verified
-- formal module import. This suffix deliberately does not declare a second T.
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.SourceColumn22
open GenericDoubleRoot Singular Weyl Cech
open Moment Moment.Transfer Moment.Transfer.GeometryMap.Reduction
open scoped TensorProduct
attribute [local instance] centralAlg
attribute [local instance high] Algebra.toModule
universe u

variable {K Γ E : Type u} [Field K] [Ring Γ] [Algebra (Cartan K) Γ] [Algebra (Ambient K) Γ]
    [Ring E] [Algebra (Ambient K) E]
    (T : Extending.Extended (MvPolynomial.X : Weyl.Vec (Cartan K)) Γ) (i : Γ →ₐ[Ambient K] E)
local notation "Z₀" => centralRing K
local notation "F₀" => (Z₀ ⊗[Ambient K] Γ)
local notation "E₀" => (Z₀ ⊗[Ambient K] E)

/-- Literal augmentation of the original vertex; i is the same input as diskAugment, not a Cech differential. -/
theorem augmented_vertex (k : Option Moment.V) :
    Cech.base Z₀ i (vertex T k) = (1:Z₀) ⊗ₜ[Ambient K] i (T.E k) := by
  unfold vertex
  rw [base_tmul]

def onSections : freeColumn T →ₗ[Z₀]
    Time.fixed (R:=Z₀) (1:E₀) (Cech.base Z₀ i (vertex T none)) :=
  (Cech.base Z₀ i).toLinearMap.restrict
    (p:=freeColumn T) (q:=Time.fixed (R:=Z₀) (1:E₀) (Cech.base Z₀ i (vertex T none))) (by
      intro x hx
      have h : x * vertex T none = x := by
        simpa only [one_mul] using (Time.mem_fixed (R:=Z₀) 1 (vertex T none) x).mp hx
      apply (Time.mem_fixed (R:=Z₀) 1 (Cech.base Z₀ i (vertex T none)) _).mpr
      change (1:E₀) * ((Cech.base Z₀ i) x) * ((Cech.base Z₀ i) (vertex T none)) = (Cech.base Z₀ i) x
      rw [one_mul, ← map_mul, h])

theorem onSections_val (x : freeColumn T) :
    (onSections T i x).val = (Cech.base Z₀ i) x.val := rfl

theorem onSections_freeOne :
    (onSections T i (freeOne T)).val = (1:Z₀) ⊗ₜ[Ambient K] i (T.E none) :=
  (onSections_val T i (freeOne T)).trans (augmented_vertex T i none)

theorem onSections_action (a : F₀) (x : freeColumn T) :
    (onSections T i (push T a x)).val =
      (Cech.base Z₀ i) a * (onSections T i x).val := by
  let β := Cech.base Z₀ i
  calc
    _ = β (push T a x).val := onSections_val T i _
    _ = β (a*x.val) := congrArg β (push_val T a x)
    _ = β a * β x.val := map_mul β _ _
    _ = _ := congrArg (fun w : E₀ => β a * w) (onSections_val T i x).symm

#print axioms augmented_vertex
#print axioms onSections_freeOne
#print axioms onSections_action
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.SourceColumn22
end
