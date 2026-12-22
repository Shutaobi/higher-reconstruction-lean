import HigherReconstruction.OddRoofFinite

/-! Actual completeness for the descending thresholds on the three
normalized graded complexes. No topological completion of the
Laurent coefficients is needed: in a fixed Lie degree the entire value
on a word, not just a single coefficient, is eventually determined. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
variable (P : Palette k I)

variable {mode : Bool} {p c i a s n u e : ℤ} {f t : Arrays P}
variable {M : ℤ} {j : Side}

abbrev Pos (j : Side) (M p : ℤ) := tail P j M 1 p

def layer (j : Side) (M p : ℤ) (m : ℕ) : Submodule k (Pos P j M p) :=
  (tail P j M ((m:ℤ)+1) p).comap (Pos P j M p).subtype

theorem layer_mono {m n : ℕ} (h : m ≤ n) : layer P j M p n ≤ layer P j M p m :=
  fun _ hx => tail_mono P (show (m:ℤ)+1 ≤ n+1 by omega) hx

theorem layer_zero : layer P j M p 0 = ⊤ := by
  apply top_unique
  intro x _
  change x.val ∈ tail P j M (((0:ℕ):ℤ) + 1) p
  simpa only [Nat.cast_zero,zero_add] using x.property

abbrev Trunc (j : Side) (M p : ℤ) (m : ℕ) := Pos P j M p ⧸ layer P j M p m

def limitSpace (j : Side) (M p : ℤ) : Submodule k ((m : ℕ) → Trunc P j M p m) where
  carrier := {x | ∀ m n (h : m ≤ n),
    Submodule.factor (layer_mono P (j:=j) (M:=M) (p:=p) h) (x n) = x m}
  zero_mem' := fun _ _ _ => map_zero _
  add_mem' := by
    intro x y hx hy m n h
    rw [Pi.add_apply,Pi.add_apply,map_add,hx m n h,hy m n h]
  smul_mem' := by
    intro c x hx m n h
    rw [show (c • x) n = c • x n from rfl,show (c • x) m = c • x m from rfl,map_smul,hx m n h]

def toLimit (j : Side) (M p : ℤ) : Pos P j M p →ₗ[k] limitSpace P j M p where
  toFun x := ⟨fun m => (layer P j M p m).mkQ x,fun _ _ _ => rfl⟩
  map_add' x y := Subtype.ext (funext fun _ => map_add _ x y)
  map_smul' c x := Subtype.ext (funext fun _ => map_smul _ c x)

variable [CharZero k]

theorem toLimit_injective : Function.Injective (toLimit P j M p) := by
  intro x y h
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply separated P (j:=j) (M:=M) (p:=p)
  intro m
  have t := congrFun (congrArg Subtype.val h) m
  exact (Submodule.Quotient.eq (layer P j M p m)).mp t

theorem realize_representatives (x : ℕ → Pos P j M p)
    (h : ∀ m n : ℕ, m ≤ n → x n - x m ∈ layer P j M p m) :
    ∃ v : Pos P j M p, ∀ n : ℕ, v - x n ∈ layer P j M p n := by
  let f : Arrays P := fun w => (x (cutoff I M p w.length)).val w
  have hf : f ∈ Pos P j M p := local_tail P fun _ => ⟨_,(x _).property,rfl⟩
  refine ⟨⟨f,hf⟩,?_⟩
  intro n
  change f - (x n).val ∈ tail P j M ((n:ℤ)+1) p
  apply local_tail P
  intro w
  let a := cutoff I M p w.length
  let b := max a n
  have h₁ : (x b).val - (x a).val ∈ tail P j M ((a:ℤ)+1) p :=
    h a b (le_max_left _ _)
  have h₂ : (x b).val - (x n).val ∈ tail P j M ((n:ℤ)+1) p :=
    h n b (le_max_right _ _)
  have e : (x b).val w = (x a).val w :=
    sub_eq_zero.mp (word_vanish P h₁ w le_rfl)
  refine ⟨_,h₂,?_⟩
  rw [Pi.sub_apply,Pi.sub_apply,e]

theorem toLimit_surjective : Function.Surjective (toLimit P j M p) := by
  intro z
  have r : ∀ n : ℕ, ∃ x : Pos P j M p, (layer P j M p n).mkQ x = z.val n :=
    fun n => (layer P j M p n).mkQ_surjective _
  choose x hx using r
  have h : ∀ m n : ℕ, m ≤ n → x n - x m ∈ layer P j M p m := by
    intro m n hmn
    have e := z.property m n hmn
    rw [← hx n,← hx m,Submodule.factor_mk] at e
    exact (Submodule.Quotient.eq _).mp e
  obtain ⟨v,hv⟩ := realize_representatives P x h
  refine ⟨v,Subtype.ext (funext fun n => ?_)⟩
  rw [← hx n]
  exact (Submodule.Quotient.eq _).mpr (hv n)

def complete (j : Side) (M p : ℤ) :
    Pos P j M p ≃ₗ[k] limitSpace P j M p :=
  LinearEquiv.ofBijective (toLimit P j M p) ⟨toLimit_injective P,toLimit_surjective P⟩

#print axioms layer_zero
#print axioms toLimit_injective
#print axioms realize_representatives
#print axioms toLimit_surjective
#print axioms complete
end Prism
end Taylor
end HigherReconstruction.OddRoof
