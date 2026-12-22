import HigherReconstruction.OddRoofDRTargetCoUnary
import HigherReconstruction.OddRoofDRTargetInvariant

/-! Degree-zero compatibility for the actual mixed Taylor matrix, before
and after the shift parity on its exact source and target tensors. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TaylorParity
open Finset DiscChart TargetAction
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open Grid.Sym
open Bang (totalD)
open scoped TensorProduct DirectSum Classical
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 150000

variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
  {P : Palette k I} {W n m : ℕ}
  (T : Series P W) (degree rate : Fin n → ℤ) (hr : ∀ i, 1 ≤ rate i)

theorem term_parity (c : Cut n m) (π : Equiv.Perm (Fin n))
    (x : ∀ i, Piece k I W degree rate i) :
    TargetCoUnary.parity (k:=k) (Degree P W) m
      (term T degree rate hr c π (PiTensorProduct.tprod k x)) =
    Weight.χ k (∑ i, degree i) • term T degree rate hr c π (PiTensorProduct.tprod k x) := by
  let b : Fin m → ℤ := fun j => totalD (sizes c) (D degree c π) j
  let y : ∀ j, Degree P W (b j) := fun j =>
    Submodule.inclusion (tail_mono P (block_pos rate hr c π j))
      (Bang.rows (sizes c) (D degree c π) (R rate c π) T (fun t => hr (readIndex c π t))
        (fun t => x (readIndex c π t)) j)
  have ht : term T degree rate hr c π (PiTensorProduct.tprod k x) =
       TargetAction.pure (k:=k) (Degree P W) b y :=
    term_at T degree rate hr c π x
  rw [ht,TargetCoUnary.parity_at,total_degree (degree:=degree) (c:=c) (π:=π)]

theorem component_parity (x : ∀ i, Piece k I W degree rate i) :
    TargetCoUnary.parity (k:=k) (Degree P W) m
      (component T degree rate hr m (PiTensorProduct.tprod k x)) =
    Weight.χ k (∑ i, degree i) • component T degree rate hr m (PiTensorProduct.tprod k x) := by
  simp only [component,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,term_parity]
  rw [Finset.smul_sum]
  apply sum_congr rfl
  intro c _
  rw [Finset.smul_sum]
  apply sum_congr rfl
  intro π _
  exact smul_comm _ _ _

def sourceParity : Mixed.sourceTensor k I W rate →ₗ[k] Mixed.sourceTensor k I W rate :=
  PiTensorProduct.map (fun i => TargetCoUnary.parityLetter (k:=k) (Mixed.Grade k I W (rate i)))

omit [Fintype I] in
theorem sourceParity_at (x : ∀ i, Piece k I W degree rate i) :
    sourceParity (k:=k) (I:=I) (W:=W) rate (Mixed.pureInput rate degree x) =
      Weight.χ k (∑ i, degree i) • Mixed.pureInput rate degree x := by
  rw [sourceParity,Mixed.pureInput,PiTensorProduct.map_tprod]
  change (PiTensorProduct.tprod k) (fun i => TargetCoUnary.parityLetter (k:=k)
      (Mixed.Grade k I W (rate i)) (TargetAction.letter (k:=k) (Mixed.Grade k I W (rate i)) (degree i) (x i))) = _
  simp only [TargetCoUnary.parityLetter_at]
  rw [(PiTensorProduct.tprod k).map_smul_univ,← TargetCoUnary.χ_sum (k:=k)]
  rfl

/-- The actual mixed degree-zero Taylor component commutes with the
specific parity operator used in the graded co-Leibniz rule. -/
theorem mixed_parity :
    (TargetCoUnary.parity (k:=k) (Degree P W) m).comp (Mixed.assemble T rate hr m) =
      (Mixed.assemble T rate hr m).comp (sourceParity (k:=k) (I:=I) (W:=W) rate) := by
  apply Mixed.mixed_ext
  intro d x
  rw [LinearMap.comp_apply,LinearMap.comp_apply,Mixed.assemble_at,sourceParity_at,
    map_smul,Mixed.assemble_at]
  exact component_parity T d rate hr x

#print axioms term_parity
#print axioms component_parity
#print axioms sourceParity_at
#print axioms mixed_parity
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TaylorParity
