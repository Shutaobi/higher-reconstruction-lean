import HigherReconstruction.HRFormsSelected
import HigherReconstruction.OddRoofPolyWindow
import HigherReconstruction.OddRoofComplete

/-! At every finite filtration cut the *same* Taylor row factors through
the source windows. We prove descent by telescope: every term of the
difference has a single slot in weight at least m+1. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open Finset
open scoped TensorProduct
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I]
variable {P : Palette k I} {W r m b : ℕ}

abbrev Full (k I : Type) [Field k] [DecidableEq I] (W : ℕ) (p : Fin r → ℤ) (i : Fin r) :=
  ↥(Weight.Pos k I W (p i+1))
abbrev Slots (k I : Type) [Field k] [DecidableEq I] (W : ℕ) (p : Fin r → ℤ) (m : ℕ)
    (i : Fin r) := Weight.Trunc k I W (p i+1) m

def fill (k I : Type) [Field k] [DecidableEq I] (W : ℕ) (d : ℤ) (m : ℕ) :
    Weight.Trunc k I W d m →ₗ[k] ((j : ℕ) → Weight.slice k I W d (1+(j:ℤ))) where
  toFun x j := if h : j<m then x ⟨j,h⟩ else 0
  map_add' x y := by
    funext j
    by_cases h : j<m <;> simp [h]
  map_smul' c x := by
    funext j
    by_cases h : j<m <;> simp [h]

def rep (k I : Type) [Field k] [DecidableEq I] (W : ℕ) (d : ℤ) (m : ℕ) :
    Weight.Trunc k I W d m →ₗ[k] Weight.Pos k I W d :=
  (Weight.product k I W d 1).symm.toLinearMap.comp (fill k I W d m)

omit [Fintype I] in
theorem window_rep {d : ℤ} (x : Weight.Trunc k I W d m) :
    Weight.window k I W d m (rep k I W d m x) = x := by
  funext i
  change Weight.product k I W d 1 ((Weight.product k I W d 1).symm (fill k I W d m x)) i.val = _
  rw [LinearEquiv.apply_symm_apply]
  exact dif_pos i.isLt

variable (T : Series P W) (p : Fin r → ℤ) (h : 0<r)
def positive : MultilinearMap k (Full k I W p) (Pos P .even (W:ℤ) ((∑ i, p i)+1)) :=
  (multilinear T p (fun _ => 1) (fun _ => le_rfl)).codRestrict _ fun x =>
    tail_mono P (show (1:ℤ) ≤ ∑ _i : Fin r, (1:ℤ) by simpa using (show (1:ℤ) ≤ (r:ℤ) by omega))
      (filtered T (fun i => (p i,(x i).val)) (fun _ => 1) (fun _ => le_rfl)
        (fun i => (x i).property))

def outCut (m : ℕ) :
    MultilinearMap k (Full k I W p) (Trunc P .even (W:ℤ) ((∑ i, p i)+1) m) :=
  (layer P .even (W:ℤ) ((∑ i, p i)+1) m).mkQ.compMultilinearMap (positive T p h)

theorem deeper (x : ∀ i, Full k I W p i) (a : Fin r → ℤ) (ha : ∀ i, 1 ≤ a i)
    (hx : ∀ i, (x i).val ∈ Weight.space k I W (p i+1) (a i))
    (bound : (m:ℤ)+1 ≤ ∑ i, a i) : outCut T p h m x = 0 := by
  change (layer P .even (W:ℤ) ((∑ i, p i)+1) m).mkQ (positive T p h x) = 0
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact tail_mono P bound (filtered T (fun i => (p i,(x i).val)) a ha hx)

theorem deeper_slot (x : ∀ i, Full k I W p i) (j : Fin r)
    (hj : x j ∈ Weight.layer k I W (p j+1) m) : outCut T p h m x = 0 := by
  let a : Fin r → ℤ := fun i => if i=j then (m:ℤ)+1 else 1
  have ha : ∀ i, 1 ≤ a i := by intro i; dsimp [a]; split <;> omega
  apply deeper T p h x a ha
  · intro i
    by_cases e : i=j
    · subst i; simpa only [a,if_pos rfl] using
        (show (x j).val ∈ Weight.space k I W (p j+1) ((m:ℤ)+1) from hj)
    · simpa only [a,if_neg e] using (x i).property
  · have t := single_le_sum (f:=a) (fun i _ => le_trans (by decide : (0:ℤ) ≤ 1) (ha i))
      (mem_univ j)
    simpa only [a,if_pos rfl] using t

theorem cut_congr (x y : ∀ i, Full k I W p i)
    (e : ∀ i, Weight.window k I W (p i+1) m (x i) = Weight.window k I W (p i+1) m (y i)) :
    outCut T p h m x = outCut T p h m y := by
  apply sub_eq_zero.mp
  have t := (outCut T p h m).map_sub_map_piecewise x y univ
  rw [Finset.piecewise_univ] at t
  rw [t]
  refine sum_eq_zero fun i _ => ?_
  apply deeper_slot T p h _ i
  simpa using (Weight.window_eq.mp (e i))

theorem high_arity (hm : m<r) (x : ∀ i, Full k I W p i) : outCut T p h m x = 0 := by
  apply deeper T p h x (fun _ => 1) (fun _ => le_rfl) (fun i => (x i).property)
  simp
  omega

def win (m : ℕ) :
    MultilinearMap k (Slots k I W p m) (Trunc P .even (W:ℤ) ((∑ i, p i)+1) m) :=
  (outCut T p h m).compLinearMap (fun i => rep k I W (p i+1) m)

theorem win_at (x : ∀ i, Full k I W p i) :
    win T p h m (fun i => Weight.window k I W (p i+1) m (x i)) = outCut T p h m x := by
  rw [win,MultilinearMap.compLinearMap_apply]
  apply cut_congr
  exact fun _ => window_rep _

theorem win_drop (hm : m ≤ b) (x : ∀ i, Slots k I W p b i) :
    Submodule.factor (layer_mono P (j:=.even) (M:=(W:ℤ)) (p:=((∑ i, p i)+1)) hm)
      (win T p h b x) = win T p h m (fun i => Weight.drop hm (x i)) := by
  let y := fun i => rep k I W (p i+1) b (x i)
  have eq : (fun i => Weight.drop hm (x i)) = fun i => Weight.window k I W (p i+1) m (y i) := by
    funext i
    rw [← Weight.drop_window hm,show Weight.window k I W (p i+1) b (y i) = x i from window_rep _]
  rw [eq,win_at]
  rfl

#print axioms window_rep
#print axioms deeper_slot
#print axioms cut_congr
#print axioms high_arity
#print axioms win_at
#print axioms win_drop
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
