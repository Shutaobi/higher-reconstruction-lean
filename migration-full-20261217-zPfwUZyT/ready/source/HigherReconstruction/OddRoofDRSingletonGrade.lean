import HigherReconstruction.OddRoofDRTargetInsertion

/-! The one-output component of each actual homogeneous input lies in the
single correct graded summand, where its value is the literal Taylor core. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector
open Finset
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid.Sym (inversions)
open scoped DirectSum TensorProduct Classical
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] {P : Palette k I} {W n : ℕ}
  (T : Series P W) (degree rate : Fin n → ℤ) (hr : ∀ i, 1 ≤ rate i)
  (x : ∀ i, Piece k I W degree rate i)

theorem singleton_term_range (c : Cut n 1) (π : Equiv.Perm (Fin n)) :
    TargetPair.single P W (term T degree rate hr c π (PiTensorProduct.tprod k x)) ∈
        LinearMap.range (TargetPair.letter P W 1 (∑ i, degree i)) := by
  have hd : Bang.totalD (sizes c) (D degree c π) (0:Fin 1) = ∑ i, degree i := by
    simpa only [Fin.sum_univ_one] using total_degree degree c π
  rw [term_at]
  simp only [TargetPair.single,PiTensorProduct.subsingletonEquiv_apply_tprod]
  rw [← hd]
  refine ⟨Submodule.inclusion (tail_mono P (block_pos rate hr c π 0))
     (Bang.rows (sizes c) (D degree c π) (R rate c π) T
       (fun t => hr (readIndex c π t)) (fun t => x (readIndex c π t)) 0),?_⟩
  rfl

theorem singleton_component_range :
    TargetPair.single P W (component T degree rate hr 1 (PiTensorProduct.tprod k x)) ∈
        LinearMap.range (TargetPair.letter P W 1 (∑ i, degree i)) := by
  simp only [component,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
  apply Submodule.sum_mem
  intro c _
  apply Submodule.sum_mem
  intro π _
  exact Submodule.smul_mem _ _ (singleton_term_range T degree rate hr x c π)

variable [CharZero k]

theorem singleton_taylor (h : Swap T) (hn : 0 < n) :
    ∃ v : TargetPair.G P W 1 (∑ i, degree i),
      TargetPair.single P W (component T degree rate hr 1 (PiTensorProduct.tprod k x)) =
        TargetPair.letter P W 1 (∑ i, degree i) v ∧
      v.val = eval T (words degree rate x) := by
  obtain ⟨v,hv⟩ := singleton_component_range T degree rate hr x
  refine ⟨v,hv.symm,?_⟩
  have hstrip : strip (P:=P) (W:=W) (TargetPair.letter P W 1 (∑ i, degree i) v) = v.val := by
    rw [TargetPair.letter,strip,DirectSum.toModule_lof]
    rfl
  rw [← hstrip,hv]
  exact exact_core T degree rate hr h hn x

#print axioms singleton_term_range
#print axioms singleton_component_range
#print axioms singleton_taylor
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector
