import HigherReconstruction.HRFormsComm
import Mathlib.Data.Fintype.Card

/-! Only form degrees 0,...,n occur. This finite bound is on *exterior*
degree, never on polynomial degree and never on the weight completion. -/
noncomputable section
namespace HigherReconstruction.HRForms
open OddRoof.DiscChart.Weight
variable {k : Type} [Field k] {n : ℕ}
set_option maxHeartbeats 800000

def wedge (k : Type) [Field k] (l : List (Fin n)) : Forms k n :=
  (l.map (fun i => x k i.succ true)).prod

theorem wedge_add (k : Type) [Field k] (l t : List (Fin n)) :
    wedge k (l++t) = wedge k l * wedge k t := by simp [wedge]

theorem wedge_cons (k : Type) [Field k] (i : Fin n) (l : List (Fin n)) :
    wedge k (i::l) = x k i.succ true * wedge k l := rfl

theorem wedge_hom (k : Type) [Field k] (l : List (Fin n)) :
    Hom (l.length : ℤ) (wedge k l) := by
  induction l with
  | nil => simpa [wedge] using Hom.scalar (n:=n) (1:k)
  | cons i l ih =>
    rw [wedge_cons,List.length_cons,Nat.cast_succ,add_comm]
    exact Hom.times (Hom.form _) ih

theorem wedge_repeat (k : Type) [Field k] [CharZero k] (l : List (Fin n)) (h : ¬l.Nodup) :
    wedge k l = 0 := by
  induction l with
  | nil => simp at h
  | cons i l ih =>
    rw [wedge_cons]
    by_cases hm : i ∈ l
    · obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hm
      have hi : Hom 1 (x k i.succ true) := Hom.form _
      rw [wedge_add,wedge_cons,← mul_assoc,hi.comm (wedge_hom k a),smul_mul_assoc,
        mul_assoc,← mul_assoc (x k i.succ true),hi.odd_square (by decide),zero_mul,
        mul_zero,smul_zero]
    · have hl : ¬l.Nodup := fun e => h (List.nodup_cons.mpr ⟨hm,e⟩)
      rw [ih hl,mul_zero]

def Kill (q : ℤ) (b : Forms k n) : Prop :=
  ∀ l : List (Fin n), (n:ℤ)<q+l.length → wedge k l * b = 0

theorem kill_base (k : Type) [Field k] [CharZero k] (n : ℕ) :
    Kill 0 (1 : Forms k n) := by
  intro l h
  have hl : ¬ l.Nodup := by
    intro hd
    have hi := hd.length_le_card
    rw [Fintype.card_fin] at hi
    omega
  rw [wedge_repeat k l hl,zero_mul]

private theorem kill_form {q : ℤ} {b : Forms k n} (hb : Kill q b)
    (i : Fin n) (l : List (Fin n)) (h : (n:ℤ)<q+1+l.length) :
    wedge k l * (x k i.succ true * b) = 0 := by
  have e := hb (l++[i]) (by simp only [List.length_append,List.length_singleton,
    Nat.cast_add,Nat.cast_one]; omega)
  rw [wedge_add,wedge_cons,show wedge k ([] : List (Fin n)) = 1 by rfl,mul_one,mul_assoc] at e
  exact e

theorem Hom.raises {p : ℤ} {a : Forms k n} (ha : Hom p a) :
    ∀ {q : ℤ} {b : Forms k n}, Kill q b → Kill (q+p) (a*b) := by
  induction ha with
  | zero => intro q b _ l _; rw [zero_mul,mul_zero]
  | scalar c =>
    intro q b hb l h
    rw [← mul_assoc,(Algebra.commutes c (wedge k l)).symm,mul_assoc,hb l (by omega),mul_zero]
  | time i =>
    intro q b hb l h
    rw [← mul_assoc,(wedge_hom k l).comm (Hom.time i),mul_zero,
      show χ k 0 = 1 by simp [χ],one_smul,mul_assoc,hb l (by omega),mul_zero]
  | form i =>
    intro q b hb l h
    cases i using Fin.cases with
    | succ i => exact kill_form hb i l h
    | zero =>
      let g : Module.End k (Forms k n) :=
        (LinearMap.mul k (Forms k n) (wedge k l)).comp ((LinearMap.mul k (Forms k n)).flip b)
      have hz := congrArg g (sumD k n)
      have tail : (∑ i : Fin n, g (x k i.succ true)) = 0 :=
        Finset.sum_eq_zero fun i _ => kill_form hb i l h
      rw [map_sum,map_zero,Fin.sum_univ_succ,tail,add_zero] at hz
      exact hz
  | plus _ _ ih₁ ih₂ =>
    intro q b hb l h
    rw [add_mul,mul_add,ih₁ hb l h,ih₂ hb l h,add_zero]
  | @times p s a c _ _ ih₁ ih₂ =>
    intro q b hb
    rw [mul_assoc,show q+(p+s) = q+s+p by omega]
    exact ih₁ (ih₂ hb)

theorem Hom.above [CharZero k] {p : ℤ} {a : Forms k n} (ha : Hom p a) (h : (n:ℤ)<p) :
    a=0 := by
  have t := ha.raises (kill_base k n) [] (by simp; exact h)
  simpa [wedge] using t

theorem piece_above (k : Type) [Field k] [CharZero k] {p : ℤ} (h : (n:ℤ)<p) :
    piece k n p = ⊥ := by
  apply bot_unique
  intro a ha
  exact Hom.above ha h

#print axioms wedge_repeat
#print axioms Hom.raises
#print axioms Hom.above
#print axioms piece_above
end HigherReconstruction.HRForms
end
