import HigherReconstruction.ContactBarTensor
import Mathlib.LinearAlgebra.Finsupp.Span

/-! A normalized bar map minus identity is locally nilpotent on words:
higher Taylor components strictly lower arity, while the unary
correction strictly raises total exterior degree at equal arity. -/

noncomputable section
namespace HigherReconstruction.ContactFormal.BarLog

open Finsupp Finset

variable {k B : Type*} [Field k]

abbrev WordSpace := List B →₀ k

def exteriorTotal (e : B → ℕ) (w : List B) : ℕ := (w.map e).sum

theorem exterior_bound (e : B → ℕ) (l : ℕ) (he : ∀ i, e i ≤ l) (w : List B) :
    exteriorTotal e w ≤ l*w.length := by
  induction w with
  | nil => simp [exteriorTotal]
  | cons x w ih =>
    have hx := he x
    simp only [exteriorTotal,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ] at ih ⊢
    omega

def rank (e : B → ℕ) (L l : ℕ) (w : List B) : ℕ :=
  (l*L+1) * w.length + (l*L-exteriorTotal e w)

theorem rank_drop (e : B → ℕ) (L l : ℕ) (he : ∀ i, e i ≤ l) (u v : List B)
    (hv : v.length ≤ L)
    (h : u.length < v.length ∨ u.length = v.length ∧ exteriorTotal e v < exteriorTotal e u) :
    rank e L l u < rank e L l v := by
  rcases h with h | ⟨h₁,h₂⟩
  · have h0 : (l*L+1)*(u.length+1) ≤ (l*L+1)*v.length :=
      Nat.mul_le_mul_left _ h
    unfold rank
    rw [Nat.mul_succ] at h0
    omega
  · have hb : exteriorTotal e u ≤ l*L :=
      (exterior_bound e l he u).trans (Nat.mul_le_mul_left _ (h₁ ▸ hv))
    unfold rank
    rw [h₁]
    omega

variable (N : Module.End k (WordSpace (k:=k) (B:=B))) (e : B → ℕ)
variable (l : ℕ)

def Triangular : Prop :=
  ∀ u v, N (Finsupp.single v 1) u ≠ 0 →
    u.length < v.length ∨ u.length = v.length ∧ exteriorTotal e v < exteriorTotal e u

def StepSupport (L r : ℕ) (x : WordSpace (k:=k) (B:=B)) : Prop :=
  ∀ w ∈ x.support, w.length ≤ L ∧ rank e L l w < r

theorem support_step (he : ∀ i, e i ≤ l) (hN : Triangular N e) {L r : ℕ}
    {x : WordSpace (k:=k) (B:=B)} (h : StepSupport e l L (r+1) x) :
    StepSupport e l L r (N x) := by
  classical
  intro u hu
  have hx : x = ∑ w ∈ x.support, x w • Finsupp.single w 1 := by
    conv_lhs => rw [← Finsupp.sum_single x]
    simp [Finsupp.sum,smul_eq_mul]
  have hne := Finsupp.mem_support_iff.mp hu
  have hw : ∃ w ∈ x.support, N (Finsupp.single w 1) u ≠ 0 := by
    by_contra! hn
    apply hne
    have hNx := congrArg N hx
    conv_lhs => rw [hNx]
    simp only [map_sum,map_smul,Finsupp.finset_sum_apply,Finsupp.smul_apply,smul_eq_mul]
    exact Finset.sum_eq_zero (fun w hw => by rw [hn w hw,mul_zero])
  obtain ⟨w,hxw,hnw⟩ := hw
  obtain ⟨hl,hr⟩ := h w hxw
  have ho := hN u w hnw
  have hd := rank_drop e L l he u w hl ho
  exact ⟨by rcases ho with q | ⟨q,_⟩ <;> omega, by omega⟩

theorem nilpotent_on_supported_cut (he : ∀ i, e i ≤ l) (hN : Triangular N e)
    (L r : ℕ) : ∀ x : WordSpace (k:=k) (B:=B),
    StepSupport e l L r x → (N^r) x = 0 := by
  induction r with
  | zero =>
    intro x hx
    have z : x = 0 := by
      ext u
      by_contra h
      exact (Nat.not_lt_zero _) (hx u (Finsupp.mem_support_iff.mpr h)).2
    simp [z]
  | succ r ih =>
    intro x hx
    rw [pow_succ,Module.End.mul_apply]
    exact ih _ (support_step N e l he hN hx)

theorem triangular_locally_nilpotent (he : ∀ i, e i ≤ l) (hN : Triangular N e) :
    LocallyNilpotent N := by
  classical
  intro x
  let L := x.support.sup List.length
  let r := x.support.sup (rank e L l) + 1
  have hs : StepSupport e l L r x := fun w hw => ⟨Finset.le_sup hw, Nat.lt_succ_of_le (Finset.le_sup hw)⟩
  have h0 := nilpotent_on_supported_cut N e l he hN L r x hs
  refine ⟨r,?_⟩
  intro i hi
  have he : ∃ j, i = r+j := ⟨i-r,by omega⟩
  obtain ⟨j,rfl⟩ := he
  rw [add_comm r j,pow_add,Module.End.mul_apply,h0,map_zero]

#print axioms triangular_locally_nilpotent
end HigherReconstruction.ContactFormal.BarLog
