import HigherReconstruction.OddRoofDRCutRead

/-! Each evaluated Taylor output factor of the joined positive cut
is the exact factor evaluated on its original unshuffled half. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.CutFactor
open Finset
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid.Sym.Power
open scoped DirectSum TensorProduct Classical
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
  {P : Palette k I} {W n l r m : ℕ}

private theorem rates_pos (rate : Fin n → ℤ) (hr : ∀ i, 1 ≤ rate i)
    {s : ℕ} (idx : Fin s → Fin n) (hs : 0 < s) : 1 ≤ ∑ i, rate (idx i) := by
  have h : (∑ _ : Fin s, (1:ℤ)) ≤ ∑ i, rate (idx i) :=
    sum_le_sum (fun i _ => hr (idx i))
  have h' : (1:ℤ) ≤ s := by exact_mod_cast hs
  exact h'.trans (by simpa using h)

private def blockEval (T : Series P W) (degree rate : Fin n → ℤ) (hr : ∀ i, 1 ≤ rate i)
    {s : ℕ} (idx : Fin s → Fin n) (hs : 0 < s) (x : ∀ i, Piece k I W degree rate i) :
    Out P W :=
  DirectSum.lof k ℤ (fun p => ↥(tail P .even (W:ℤ) 1 (p+1)))
    (∑ i, degree (idx i))
    (Submodule.inclusion (tail_mono P (rates_pos rate hr idx hs))
      (bounded T (degree ∘ idx) (rate ∘ idx) (fun i => hr (idx i)) (fun i => x (idx i))))

private theorem blockEval_cast (T : Series P W) (degree rate : Fin n → ℤ)
    (hr : ∀ i, 1 ≤ rate i) {a b : ℕ} (h : a=b)
    (ix : Fin b → Fin n) (ha : 0 < a) (hb : 0 < b) (x : ∀ i, Piece k I W degree rate i) :
    blockEval T degree rate hr (fun j => ix (Fin.cast h j)) ha x = blockEval T degree rate hr ix hb x := by
  subst b
  rfl

def termFactor (T : Series P W) (degree rate : Fin n → ℤ) (hr : ∀ i, 1 ≤ rate i)
    (c : Cut n m) (π : Equiv.Perm (Fin n)) (x : ∀ i, Piece k I W degree rate i) (j : Fin m) :
    Out P W :=
  blockEval T degree rate hr (fun t => readIndex c π ⟨j,t⟩) (sizes_pos c j) x

theorem term_readFactors (T : Series P W) (degree rate : Fin n → ℤ) (hr : ∀ i, 1 ≤ rate i)
    (c : Cut n m) (π : Equiv.Perm (Fin n)) (x : ∀ i, Piece k I W degree rate i) :
    term T degree rate hr c π (PiTensorProduct.tprod k x) =
      PiTensorProduct.tprod k (termFactor T degree rate hr c π x) := by
  rw [term_at]
  rfl

variable (T : Series P W) (degree rate : Fin n → ℤ) (hr : ∀ i, 1 ≤ rate i)
  (s : Sides n l r) (t : Slice.Pieces s.a s.b) (x : ∀ i, Piece k I W degree rate i)

theorem left_factor (j : Fin l) :
    termFactor T degree rate hr (joinCut s) (permFactor s t) x (Fin.castAdd r j) =
      termFactor T (degree ∘ leftIndex s t) (rate ∘ leftIndex s t) (fun i => hr (leftIndex s t i))
        s.left t.2.1 (fun i => x (leftIndex s t i)) j := by
  unfold termFactor
  have eq : (fun u : Fin (sizes (joinCut s) (Fin.castAdd r j)) =>
        readIndex (joinCut s) (permFactor s t) ⟨Fin.castAdd r j,u⟩) =
      fun u => leftIndex s t (readIndex s.left t.2.1 ⟨j,Fin.cast (joined_left s j) u⟩) := by
    funext u
    exact read_join_left s t j u
  rw [eq]
  exact blockEval_cast T degree rate hr (joined_left s j)
    (fun v => leftIndex s t (readIndex s.left t.2.1 ⟨j,v⟩)) (sizes_pos (joinCut s) _)
    (sizes_pos s.left j) x

theorem right_factor (j : Fin r) :
    termFactor T degree rate hr (joinCut s) (permFactor s t) x (Fin.natAdd l j) =
      termFactor T (degree ∘ rightIndex s t) (rate ∘ rightIndex s t) (fun i => hr (rightIndex s t i))
        s.right t.2.2 (fun i => x (rightIndex s t i)) j := by
  unfold termFactor
  have eq : (fun u : Fin (sizes (joinCut s) (Fin.natAdd l j)) =>
        readIndex (joinCut s) (permFactor s t) ⟨Fin.natAdd l j,u⟩) =
      fun u => rightIndex s t (readIndex s.right t.2.2 ⟨j,Fin.cast (joined_right s j) u⟩) := by
    funext u
    exact read_join_right s t j u
  rw [eq]
  exact blockEval_cast T degree rate hr (joined_right s j)
    (fun v => rightIndex s t (readIndex s.right t.2.2 ⟨j,v⟩)) (sizes_pos (joinCut s) _)
    (sizes_pos s.right j) x

#print axioms term_readFactors
#print axioms left_factor
#print axioms right_factor
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.CutFactor
