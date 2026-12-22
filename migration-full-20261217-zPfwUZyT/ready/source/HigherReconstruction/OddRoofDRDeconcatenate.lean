import HigherReconstruction.OddRoofDRJoinTerm
import HigherReconstruction.OddRoofDROrderedSplit

/-! Deconcatenation of the actual finite Taylor component with its original
positive-cut and Koszul normalization. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.CutFactor
open Finset
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid.Sym (inversions)
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid.Sym.Power
open scoped TensorProduct Classical
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
  {P : Palette k I} {W n l r : ℕ}
  (T : Series P W) (degree rate : Fin n → ℤ) (hr : ∀ i, 1 ≤ rate i)
  (x : ∀ i, Piece k I W degree rate i) (s : Sides n l r) (t : Slice.Pieces s.a s.b)

def leftTerm : ⨂[k] (_ : Fin l), Out P W :=
  term T (degree ∘ leftIndex s t) (rate ∘ leftIndex s t)
    (fun i => hr (leftIndex s t i)) s.left t.2.1
    (PiTensorProduct.tprod k (fun i => x (leftIndex s t i)))

def rightTerm : ⨂[k] (_ : Fin r), Out P W :=
  term T (degree ∘ rightIndex s t) (rate ∘ rightIndex s t)
    (fun i => hr (rightIndex s t i)) s.right t.2.2
    (PiTensorProduct.tprod k (fun i => x (rightIndex s t i)))

theorem split_term :
    OrderedSplit.out P W l r (term T degree rate hr (joinCut s) (permFactor s t)
      (PiTensorProduct.tprod k x)) =
      leftTerm T degree rate hr x s t ⊗ₜ[k] rightTerm T degree rate hr x s t := by
  rw [term_readFactors,OrderedSplit.out_at,leftTerm,rightTerm,term_readFactors,term_readFactors]
  congr 1 <;> congr 1
  · funext i
    exact left_factor T degree rate hr s t x i
  · funext i
    exact right_factor T degree rate hr s t x i

def weightedLeft : ⨂[k] (_ : Fin l), Out P W :=
  (Weight.χ k (inversions (degree ∘ leftIndex s t) t.2.1) * internal k s.left) •
    leftTerm T degree rate hr x s t

def weightedRight : ⨂[k] (_ : Fin r), Out P W :=
  (Weight.χ k (inversions (degree ∘ rightIndex s t) t.2.2) * internal k s.right) •
    rightTerm T degree rate hr x s t

def unshuffleWeight : k := Weight.χ k (inversions (fullDegree s degree) t.1.val)

theorem split_weighted_term :
    OrderedSplit.out P W l r ((Weight.χ k (inversions degree (permFactor s t)) *
        internal k (joinCut s)) • term T degree rate hr (joinCut s) (permFactor s t) (PiTensorProduct.tprod k x)) =
      unshuffleWeight (k:=k) degree s t •
        (weightedLeft T degree rate hr x s t ⊗ₜ[k] weightedRight T degree rate hr x s t) := by
  rw [map_smul,split_term,weight_deconcatenate]
  simp only [weightedLeft,weightedRight,unshuffleWeight,TensorProduct.tmul_smul,← TensorProduct.smul_tmul',
    smul_smul]
  congr 1
  have hl : Slice.left (fullDegree s degree ∘ t.1.val) = degree ∘ leftIndex s t := rfl
  have hright : Slice.right (fullDegree s degree ∘ t.1.val) = degree ∘ rightIndex s t := rfl
  rw [hl,hright]
  ring

theorem deconcatenate_terms :
    OrderedSplit.out P W l r (component T degree rate hr (l+r) (PiTensorProduct.tprod k x)) =
      ∑ s : Sides n l r, ∑ t : Slice.Pieces s.a s.b, unshuffleWeight (k:=k) degree s t •
        (weightedLeft T degree rate hr x s t ⊗ₜ[k] weightedRight T degree rate hr x s t) := by
  simp only [component,LinearMap.sum_apply,LinearMap.smul_apply,map_sum]
  rw [term_reindex]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro t _
  exact split_weighted_term T degree rate hr x s t

#print axioms split_term
#print axioms split_weighted_term
#print axioms deconcatenate_terms
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.CutFactor
