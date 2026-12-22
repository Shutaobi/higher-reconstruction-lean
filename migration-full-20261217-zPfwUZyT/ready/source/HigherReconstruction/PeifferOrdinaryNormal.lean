import HigherReconstruction.PeifferOrdinarySlots

/-! # The Hochschild differential preserves normalized slots and raises arity by one -/
noncomputable section
namespace HigherReconstruction.FixedPhi
namespace Ordinary

variable {k C D A B M N : Type*} [Field k] [CommRing C] [CommRing D]
  [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  [AddCommGroup M] [AddCommGroup N]
  [Module k M] [Module k N] [Module C M] [Module D N]

variable (a : Actions k C A M) {f : List A → M} (hf : Normal k f)
include hf

theorem rest_normal (x : A) : Normal k (rest a f x) := by
  constructor
  · intro p q y z
    induction p generalizing f x with
    | nil =>
      have s : f ((x*y+x*z)::q) = f (x*y::q) + f (x*z::q) := hf.add [] q _ _
      simp only [List.nil_append,rest,mul_add,s,rest_add a (hf.head x)]
      abel
    | cons b p ih =>
      have s := hf.add (x*b::p) q y z
      simp only [List.cons_append,rest] at s ⊢
      rw [s,ih (hf.head x) b]
      abel
  · intro p q c y
    induction p generalizing f x with
    | nil =>
      have s : f ((c • (x*y))::q) = c • f (x*y::q) := hf.smul [] q _ _
      simp only [List.nil_append,rest,mul_smul_comm,s,rest_smul a (hf.head x),smul_sub]
    | cons b p ih =>
      have s := hf.smul (x*b::p) q c y
      simp only [List.cons_append,rest] at s ⊢
      rw [s,ih (hf.head x) b,smul_sub]
  · intro p q
    induction p generalizing f x with
    | nil =>
      simp only [List.nil_append,rest,mul_one,rest_one a (hf.head x),sub_self]
    | cons b p ih =>
      have s := hf.one (x*b::p) q
      simp only [List.cons_append,rest] at s ⊢
      rw [s,ih (hf.head x) b,sub_self]

theorem delta_normal : Normal k (delta a f) := by
  constructor
  · intro p q y z
    cases p with
    | nil =>
      simp only [List.nil_append,delta,map_add,LinearMap.add_apply,rest_add a hf]
      abel
    | cons x p =>
      simp only [List.cons_append,delta,hf.add,map_add,(rest_normal a hf x).add]
      abel
  · intro p q c y
    cases p with
    | nil =>
      simp only [List.nil_append,delta,map_smul,LinearMap.smul_apply,rest_smul a hf,smul_sub]
    | cons x p =>
      simp only [List.cons_append,delta,hf.smul,map_smul,(rest_normal a hf x).smul,smul_sub]
  · intro p q
    cases p with
    | nil => simp only [List.nil_append,delta,a.L_one,rest_one a hf,sub_self]
    | cons x p =>
      simp only [List.cons_append,delta,hf.one,map_zero,(rest_normal a hf x).one,sub_self]

omit hf
def Pure (n : ℤ) (f : List A → M) : Prop := ∀ l : List A, (l.length : ℤ) ≠ n → f l = 0

theorem rest_pure {n : ℤ} (h : Pure n f) (x : A) : Pure n (rest a f x) := by
  intro l e
  induction l generalizing f x n with
  | nil => simp [rest,h [] e]
  | cons y l ih =>
    have u : Pure (n-1) (fun w => f (x::w)) := by
      intro w hw
      apply h
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
      omega
    rw [rest,h (x*y::l) e,ih u y,sub_self]
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at e
    omega

theorem delta_pure {n : ℤ} (h : Pure n f) : Pure (n+1) (delta a f) := by
  rintro (_|⟨x,l⟩) e
  · rfl
  simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at e
  have ne : (l.length : ℤ) ≠ n := by omega
  rw [delta,h _ ne,rest_pure a h x _ ne,map_zero,sub_self]

#print axioms delta_normal
#print axioms delta_pure
end Ordinary
end HigherReconstruction.FixedPhi

