import HigherReconstruction.OddRoofPolyWindow
/-! Genuine inverse limit of the successive weight quotients of
the positive Lie-degree-d submodule. Coordinate stabilization uses
the exact weight of each Laurent/exterior/formal monomial. -/
noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart.Weight
open Finset MvPowerSeries
open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open HigherReconstruction.Moser.FormalFlow
open HigherReconstruction.Characteristic.K.HExt
variable {k I : Type*} [Field k]
set_option maxHeartbeats 800000

variable [DecidableEq I] {W : ℕ} {d : ℤ}

def limitSpace (k I : Type*) [Field k] [DecidableEq I] (W : ℕ) (d : ℤ) : Submodule k ((m : ℕ) → Trunc k I W d m) where
  carrier := {x | ∀ m n (h : m ≤ n),
    drop h (x n) = x m}
  zero_mem' := fun _ _ _ => map_zero _
  add_mem' := by
    intro x y hx hy m n h
    rw [Pi.add_apply,Pi.add_apply,map_add,hx m n h,hy m n h]
  smul_mem' := by
    intro c x hx m n h
    rw [show (c • x) n = c • x n from rfl,show (c • x) m = c • x m from rfl,map_smul,hx m n h]

def toLimit (k I : Type*) [Field k] [DecidableEq I] (W : ℕ) (d : ℤ) : Pos k I W d →ₗ[k] limitSpace k I W d where
  toFun x := ⟨fun m => window k I W d m x,fun _ _ _ => rfl⟩
  map_add' x y := Subtype.ext (funext fun _ => map_add _ x y)
  map_smul' c x := Subtype.ext (funext fun _ => map_smul _ c x)


theorem toLimit_injective : Function.Injective (toLimit k I W d) := by
  intro x y h
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply separated (W:=W) (d:=d)
  intro m
  have t := congrFun (congrArg Subtype.val h) m
  exact window_eq.mp t

theorem realize_representatives (x : ℕ → Pos k I W d)
    (h : ∀ m n : ℕ, m ≤ n → x n - x m ∈ layer k I W d m) :
    ∃ v : Pos k I W d, ∀ n : ℕ, v - x n ∈ layer k I W d n := by
  obtain ⟨v,hv⟩ := realize (d:=d) (S:=fun j : Key I => 1 ≤ wt W j)
    (fun j => entry j (x (wt W j).toNat).val)
  refine ⟨v,fun n => ?_⟩
  change v.val - (x n).val ∈ space k I W d ((n:ℤ)+1)
  apply (low_iff ((space k I W d 1).sub_mem v.property (x n).property)).2
  intro j hj
  rw [map_sub]
  by_cases hz : Fits d (fun i : Key I => 1 ≤ wt W i) j
  · rw [hv j hz]
    apply sub_eq_zero.mpr
    have t : (x n).val - (x (wt W j).toNat).val ∈ space k I W d ((wt W j).toNat+1 : ℤ) :=
      h _ n (by omega)
    have e := high_zero t (j:=j) (by omega)
    rw [map_sub,sub_eq_zero] at e
    exact e.symm
  rw [v.property _ hz,(x n).property _ hz,sub_zero]

theorem toLimit_surjective : Function.Surjective (toLimit k I W d) := by
  intro z
  have r : ∀ n : ℕ, ∃ x : Pos k I W d, window k I W d n x = z.val n :=
    fun n => window_onto _
  choose x hx using r
  have h : ∀ m n : ℕ, m ≤ n → x n - x m ∈ layer k I W d m := by
    intro m n hmn
    have e := z.property m n hmn
    rw [← hx n,← hx m,drop_window] at e
    exact window_eq.mp e
  obtain ⟨v,hv⟩ := realize_representatives x h
  refine ⟨v,Subtype.ext (funext fun n => ?_)⟩
  rw [← hx n]
  exact window_eq.mpr (hv n)

def complete (k I : Type*) [Field k] [DecidableEq I] (W : ℕ) (d : ℤ) :
    Pos k I W d ≃ₗ[k] limitSpace k I W d :=
  LinearEquiv.ofBijective (toLimit k I W d) ⟨toLimit_injective,toLimit_surjective⟩

#print axioms toLimit_injective
#print axioms realize_representatives
#print axioms toLimit_surjective
#print axioms complete

end HigherReconstruction.OddRoof.DiscChart.Weight
