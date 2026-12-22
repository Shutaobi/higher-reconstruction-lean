import HigherReconstruction.OddRoofPolyProduct
/-! The m-th quotient is exactly the product of weights 1 through m,
including the empty product for m = 0. -/
noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart.Weight
open Finset MvPowerSeries
open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open HigherReconstruction.Moser.FormalFlow
open HigherReconstruction.Characteristic.K.HExt
variable {k I : Type*} [Field k]
set_option maxHeartbeats 800000


variable [DecidableEq I] {W : ℕ} {d : ℤ}

abbrev Pos (k I : Type*) [Field k] [DecidableEq I] (W : ℕ) (d : ℤ) := space k I W d 1

def layer (k I : Type*) [Field k] [DecidableEq I] (W : ℕ) (d : ℤ) (m : ℕ) : Submodule k (Pos k I W d) :=
  (space k I W d ((m:ℤ)+1)).comap (Pos k I W d).subtype

theorem layer_mono {m n : ℕ} (h : m ≤ n) : layer k I W d n ≤ layer k I W d m :=
  fun _ hx => space_mono (show (m:ℤ)+1 ≤ n+1 by omega) hx

theorem layer_zero : layer k I W d 0 = ⊤ := by
  apply top_unique
  intro x _
  change x.val ∈ space k I W d (((0:ℕ):ℤ) + 1)
  simpa only [Nat.cast_zero,zero_add] using x.property

variable {m : ℕ}

abbrev Window (k I : Type*) [Field k] [DecidableEq I] (W : ℕ) (d : ℤ) (m : ℕ) :=
  (n : Fin m) → slice k I W d (1 + (n.val:ℤ))

def window (k I : Type*) [Field k] [DecidableEq I] (W : ℕ) (d : ℤ) (m : ℕ) :
    Pos k I W d →ₗ[k] Window k I W d m where
  toFun x n := product k I W d 1 x n.val
  map_add' x y := funext fun n => congrFun (map_add (product k I W d 1) x y) n.val
  map_smul' a x := funext fun n => congrFun (map_smul (product k I W d 1) a x) n.val

theorem window_ker : layer k I W d m = LinearMap.ker (window k I W d m) := by
  apply Submodule.ext
  intro x
  rw [LinearMap.mem_ker]
  change x.val ∈ space k I W d ((m:ℤ)+1) ↔ _
  rw [add_comm (m:ℤ),product_filtration]
  exact ⟨fun h => funext fun n => h n.val n.isLt,
    fun h n hn => congrFun h ⟨n,hn⟩⟩

theorem window_onto : Function.Surjective (window k I W d m) := by
  intro y
  let v : (n : ℕ) → slice k I W d (1 + (n:ℤ)) := fun n => if h : n < m then y ⟨n,h⟩ else 0
  obtain ⟨x,hx⟩ := (product k I W d 1).surjective v
  refine ⟨x,funext fun n => ?_⟩
  change product k I W d 1 x n.val = _
  rw [hx]
  exact dif_pos n.isLt


/-- Quotient by the literal submodule, with the ideal projection
factoring through the stated equivalence. -/
def IsQuotient {V Z : Type*} [AddCommGroup V] [AddCommGroup Z] [Module k V] [Module k Z]
    (U : Submodule k V) (f : V →ₗ[k] Z) : Prop :=
  ∃ e : (V ⧸ U) ≃ₗ[k] Z, ∀ x, e (U.mkQ x) = f x

omit [DecidableEq I] in
theorem quotient_of_exact {V Z : Type*} [AddCommGroup V] [AddCommGroup Z] [Module k V]
    [Module k Z] (U : Submodule k V) (f : V →ₗ[k] Z)
    (h : U = LinearMap.ker f) (e : Function.Surjective f) : IsQuotient U f := by
  let q := U.liftQ f h.le
  have b : Function.Bijective q := by
    constructor
    · intro x y hxy
      obtain ⟨x,rfl⟩ := U.mkQ_surjective x
      obtain ⟨y,rfl⟩ := U.mkQ_surjective y
      change f x = f y at hxy
      apply (Submodule.Quotient.eq U).mpr
      rw [h,LinearMap.mem_ker,map_sub,hxy,sub_self]
    · intro y
      obtain ⟨x,hx⟩ := e y
      exact ⟨U.mkQ x,hx⟩
  exact ⟨LinearEquiv.ofBijective q b,fun _ => rfl⟩

theorem window_quotient :
    IsQuotient (k:=k) (V:= ↥(Pos k I W d)) (Z:=Window k I W d m) (layer k I W d m) (window k I W d m) :=
  quotient_of_exact (k:=k) (V:= ↥(Pos k I W d)) (Z:=Window k I W d m)
    _ _ window_ker window_onto

theorem window_eq {x y : Pos k I W d} :
    window k I W d m x = window k I W d m y ↔ x - y ∈ layer k I W d m := by
  rw [window_ker,LinearMap.mem_ker]
  have e : window k I W d m (x - y) + window k I W d m y = window k I W d m x := by
    rw [← map_add]
    exact congrArg (window k I W d m) (sub_add_cancel x y)
  constructor
  · intro h
    exact add_right_cancel (e.trans (h.trans (zero_add _).symm))
  intro h
  rw [h,zero_add] at e
  exact e.symm

abbrev Trunc (k I : Type*) [Field k] [DecidableEq I] (W : ℕ) (d : ℤ) (m : ℕ) := Window k I W d m

def drop {n : ℕ} (h : m ≤ n) : Trunc k I W d n →ₗ[k] Trunc k I W d m where
  toFun x i := x (Fin.castLE h i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem drop_window {n : ℕ} (h : m ≤ n) (x : Pos k I W d) :
    drop h (window k I W d n x) = window k I W d m x := rfl

#print axioms layer_zero
#print axioms window_ker
#print axioms window_onto
#print axioms quotient_of_exact
#print axioms window_quotient
#print axioms drop_window
end HigherReconstruction.OddRoof.DiscChart.Weight
