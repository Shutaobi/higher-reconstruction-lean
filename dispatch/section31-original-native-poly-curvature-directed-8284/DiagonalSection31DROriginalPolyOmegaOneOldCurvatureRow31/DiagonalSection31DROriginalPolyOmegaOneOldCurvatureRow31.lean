import HigherReconstruction.HRFormsActualOps

/-! Read an individual native Ω₁ curvature row in the old finite
CompletedInterval.Equations, and reinsert the same row in the other
 direction. No simultaneous native curvature iff is elaborated. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.CompletedInterval (Equations)
open scoped TensorProduct
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I] [CharZero k]

omit [CharZero k] in
def nativePolyOmegaOne_oldCurvatureRow31 (o : Weight.Labels I) (W : ℕ)
    (z : DR.Vectors.chain k I W 1 × DR.Vectors.chain k I W 0)
    (m : ℕ) : Prop :=
  let V := Weight.Trunc k I W 1 m
  let E := Weight.Trunc k I W 2 m
  let D : V →ₗ[k] E := 0
  let R : V →ₗ[k] V →ₗ[k] E := DR.Vectors.op o k W 1 1 m
  let dRow : E ⊗[k] Polynomial k := D.rTensor (Polynomial k) (z.1.val m)
  let bRow : E ⊗[k] Polynomial k := HigherReconstruction.OddRoof.CompletedInterval.bracket (k:=k) (V:=V) (U:=V) (W:=E) R (z.1.val m) (z.1.val m)
  dRow + (2:k)⁻¹ • bRow = 0

theorem nativePolyOmegaOne_oldCurvatureRow31_of_level (o : Weight.Labels I) (W : ℕ)
    (u v : Left o W k) (z : DR.Vectors.chain k I W 1 × DR.Vectors.chain k I W 0)
    (m : ℕ) (h : DR.Vectors.level u v m (z.1.val m) (z.2.val m)) :
    nativePolyOmegaOne_oldCurvatureRow31 o W z m :=
  h.curvature

#print axioms nativePolyOmegaOne_oldCurvatureRow31
#print axioms nativePolyOmegaOne_oldCurvatureRow31_of_level
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
