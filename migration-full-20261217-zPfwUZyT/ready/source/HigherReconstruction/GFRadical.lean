import HigherReconstruction.GFHead
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# The common kernel of the vertex characters acts nilpotently
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Relabel
open Edge
universe u
variable {K B : Type u} [Field K] [Ring B] [Algebra K B]
set_option maxHeartbeats 1800000
open Vanish Length
variable {D : Diagram (0 : Weyl.Vec K) B} (p : Presented D)



def diagonal : B →ₗ[K] B where
  toFun x := ∑ i, χ p i x • D.E i
  map_add' x y := by simp only [map_add,add_smul,Finset.sum_add_distrib]
  map_smul' k x := by simp only [map_smul,RingHom.id_apply,Finset.smul_sum,smul_smul,smul_eq_mul]

theorem diagonal_vertex (i : V) : diagonal p (D.E i) = D.E i := by
  change ∑ j, χ p j (D.E i) • D.E j = _
  simp [χ_e,ite_smul]

theorem diagonal_step (a : Edge) (x : B) : diagonal p (D.X a * x) = 0 := by
  change ∑ j, χ p j (D.X a * x) • D.E j = _
  simp [χ_a]

theorem prolong {n : ℕ} {x : B} (hx : Halt D n x) (i : V) (w : List Edge) :
    Halt D n (x * path D i w) := by
  induction w generalizing x with
  | nil =>
    rw [path_nil]
    cases n with
    | zero => rw [Halt] at hx ⊢;rw [hx,zero_mul]
    | succ n =>
      rw [Halt]
      intro a
      rw [mul_assoc,vertex_edge]
      split
      · exact follow hx a
      · rw [mul_zero];exact halted _ _
  | cons a w ih =>
    rw [path_cons,←mul_assoc]
    cases n with
    | zero => rw [Halt] at hx ⊢;rw [hx,zero_mul,zero_mul]
    | succ n => exact ih (wait (follow hx a))

theorem consume {n : ℕ} {x : B} (hx : Halt D (n+1) x) (y : B) :
    Halt D n (x * (y - diagonal p y)) := by
  have hy : y ∈ layer D 11 := by rw [bounded p];trivial
  refine Submodule.span_induction
    (p:=fun z _ => Halt D n (x * (z - diagonal p z))) ?_ ?_ ?_ ?_ hy
  · intro z hz
    obtain ⟨i,w,_,rfl⟩ := Set.mem_iUnion.mp hz
    cases w with
    | nil => rw [path_nil,diagonal_vertex,sub_self,mul_zero];exact halted _ _
    | cons a w =>
      rw [path_cons,diagonal_step,sub_zero,←mul_assoc]
      exact prolong (follow hx a) _ _
  · change Halt D n (x * (0 - diagonal p 0))
    rw [map_zero,sub_zero,mul_zero];exact halted _ _
  · intro y z _ _ hy hz
    rw [map_add,add_sub_add_comm,mul_add]
    exact Vanish.add hy hz
  · intro r z _ hz
    rw [map_smul,←smul_sub,mul_smul_comm,Algebra.smul_def]
    exact Vanish.mul _ hz

theorem nil {y : B} (h : ∀ i, χ p i y = 0) : y^12 = 0 := by
  have zy : diagonal p y = 0 := by
    change ∑ j, χ p j y • D.E j = _
    simp [h]
  have step (n m : ℕ) (e : m+n = 12) : Halt D n (y^m) := by
    induction m generalizing n with
    | zero =>
      have q : n = 12 := by omega
      rw [q,pow_zero]
      exact halt (centered _ (by intro i; simp))
    | succ m ih =>
      have a := consume p (ih (n+1) (by omega)) y
      rwa [zy,sub_zero,←pow_succ] at a
  exact step 0 12 (by decide)

theorem unit {y : B} (h : ∀ i, χ p i y = 1) : IsUnit y := by
  have hn : IsNilpotent (1-y) := ⟨12,nil p (by intro i;rw [map_sub,map_one,h,sub_self])⟩
  simpa only [sub_sub_cancel] using hn.isUnit_one_sub

#print axioms consume
#print axioms nil
#print axioms unit
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Relabel

