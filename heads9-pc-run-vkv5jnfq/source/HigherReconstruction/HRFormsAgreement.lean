import HigherReconstruction.HRFormsLegs
import HigherReconstruction.HRFormsResidual
import HigherReconstruction.HRFormsShared
import HigherReconstruction.HRFormsZeroCompare

/- HRFormsActualVertex | source f6d8dc4d9dcf0f22f707ddb10b577533d9b67802241173a00d31f00da760dc24
Identifies the scalar obstruction at every window with the original Weight.Shell.b and IntervalQuotient.curv, and therefore gives genuine equivalences from the weighted positive MC vertices and normalized MC vertices to the points of the constructed full simplicial zero loci. The analogous Ω₁ statement and an MC-preserving map are separate.
The target Ω₀ construction now derives all three side identifications together and specializes back to the literal even tower. -/

/-! Identifying the genuine Ω₀ points with the previous projection towers
and thereby with the exact positive MC elements used in DR.Simplicial. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I]
variable {W m : ℕ}
set_option maxHeartbeats 650000

theorem src_residual (o : Weight.Labels I) (x : Weight.Trunc k I W 1 m) :
    (polyOps k o W).residual m x = (2:k)⁻¹ • Weight.Shell.b o x x := by
  change 0 + (2:k)⁻¹ • ((Weight.χ k 0 • DR.Vectors.op o k W 1 1 m) x x) = _
  rw [zero_add,show Weight.χ k 0 = 1 by simp [Weight.χ],one_smul,DR.Vectors.op_at]

variable [CharZero k] (P : Palette k I) (o : Weight.Labels I)

variable (j : Side) (M : ℤ)
theorem tgt_residual (x : Trunc P j M 1 m) :
    (Legs.ops P j M).residual m x = IntervalQuotient.curv (P:=P) (j:=j) (M:=M) x := by
  change IntervalQuotient.d P j M 1 m x +
    (2:k)⁻¹ • ((Weight.χ k 0 • IntervalQuotient.b P j M 1 1 m) x x) = _
  rw [show Weight.χ k 0 = 1 by simp [Weight.χ],one_smul]
  rfl

omit [CharZero k] in
theorem src_law (x : (polyOps k o W).Zero 0) :
    (polyOps k o W).MC x ↔ DR.Vectors.law o ((polyOps k o W).axis x) := by
  rw [Ops.residual_iff]
  exact forall_congr' fun m => ⟨fun h => (src_residual o
    (TensorProduct.rid k (Weight.Trunc k I W 1 m) (((polyOps k o W).axis x).val m))).symm.trans h,
    fun h => (src_residual o
    (TensorProduct.rid k (Weight.Trunc k I W 1 m) (((polyOps k o W).axis x).val m))).trans h⟩

theorem tgt_law (x : (Legs.ops P j M).Zero 0) :
    (Legs.ops P j M).MC x ↔ DR.Hochschild.law (P:=P) (j:=j) (M:=M) ((Legs.ops P j M).axis x) := by
  rw [Ops.residual_iff]
  exact forall_congr' fun m => ⟨fun h => (tgt_residual P j M
    (TensorProduct.rid k (Trunc P j M 1 m) (((Legs.ops P j M).axis x).val m))).symm.trans h,
    fun h => (tgt_residual P j M
    (TensorProduct.rid k (Trunc P j M 1 m) (((Legs.ops P j M).axis x).val m))).trans h⟩

def srcPoints : Left o W k ≃ (polyMC k o W).obj 0 :=
  (DR.Vectors.points k o W).trans
    (((polyOps k o W).axis).subtypeEquiv (src_law o)).symm

def sidePoints : DR.Vert P j M ≃ (Legs.dom P j M).obj 0 :=
  (DR.Hochschild.points P j M).trans
    (((Legs.ops P j M).axis).subtypeEquiv (tgt_law P j M)).symm

def tgtPoints : DR.Vert P .even (W:ℤ) ≃ (hochMC P W).obj 0 := sidePoints P .even (W:ℤ)

#print axioms sidePoints
#print axioms src_law
#print axioms tgt_law
#print axioms srcPoints
#print axioms tgtPoints
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end

/- HRFormsAgreement | source ef08b80f5da70605ec7fa2de987b5ca6d872178ddec0f44fd4d68f6e4f0f5740
On actual Ω₀ MC vertices, the sum obtained by first interlacing tensor rows, then all homogeneous profiles and factorial-weighted arities, is literally the earlier positive MC pushforward. This equality uses the preexisting Swap/Core for the prescribed pushforward; it does not postulate an MC-preserving simplicial arrow. -/

/-! The explicit completed series, on the actual Ω₀ point of the source,
is the actual Ω₀ point of the prescribed pushforward. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
variable {k I : Type} [Field k] [CharZero k] [DecidableEq I] [Fintype I]
variable {P : Palette k I} {W : ℕ} {o : Weight.Labels I}
set_option maxHeartbeats 640000

theorem srcPoints_zero (u : Left o W k) :
    (srcPoints (k:=k) o u).val 0 = srcUnit (DR.Vectors.initial u) := by
  apply (srcAxis k I W).injective
  rw [srcUnit_chart]
  exact ((polyOps k o W).axis).apply_symm_apply (DR.Vectors.chart k I W (DR.Vectors.initial u))

theorem tgtPoints_zero (v : DR.Vert P .even (W:ℤ)) :
    (tgtPoints P (W:=W) v).val 0 = tgtUnit (DR.Hochschild.initial v) := by
  apply (tgtAxis P W).injective
  rw [tgtUnit_chart]
  exact ((hochOps P W).axis).apply_symm_apply (DR.Hochschild.chart P .even (W:ℤ)
    (DR.Hochschild.initial v))

theorem typed_zero (u : Left o W k) :
    transport k o W 0 (srcPoints (k:=k) o u).val 0 = unitInput 0 (DR.Vectors.initial u) :=
  srcPoints_zero u

theorem scalar_result (T : Series P W) (u : Left o W k) :
    onForms o T (srcPoints (k:=k) o u).val 0 = tgtUnit (vertexValue T (DR.Vectors.initial u)) := by
  let x := transport k o W 0 (srcPoints (k:=k) o u).val
  refine (pointForm_degree T 0 x).unique (pointGrade_read T x 0) ?_
  apply Subtype.ext
  funext m
  rw [pointForm_zero T x (DR.Vectors.initial u) (typed_zero u)]
  change (piece k 0 0).subtype.lTensor (towerOut P W 0 m)
    (IntervalQuotient.cut P .even (W:ℤ) 1 m (vertexValue T (DR.Vectors.initial u)) ⊗ₜ[k]
      unitForm k 0) = _
  rw [LinearMap.lTensor_tmul]
  rfl

theorem agrees (T : Series P W) (hs : Swap T) (hc : Core T o) (u : Left o W k) :
    onForms o T (srcPoints (k:=k) o u).val =
      (tgtPoints P (W:=W) (DR.push T hs hc u)).val := by
  apply (hochOps P W).pointEquiv.injective
  change onForms o T (srcPoints (k:=k) o u).val 0 =
      (tgtPoints P (W:=W) (DR.push T hs hc u)).val 0
  rw [scalar_result,tgtPoints_zero]
  rfl

#print axioms srcPoints_zero
#print axioms tgtPoints_zero
#print axioms scalar_result
#print axioms agrees
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
