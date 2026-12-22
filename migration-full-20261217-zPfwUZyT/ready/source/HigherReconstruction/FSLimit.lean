import HigherReconstruction.FSGraph

/-!
# Coincidence of limits for cofinal pullback filtrations
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Submodule
universe u
variable {R P : Type u} [CommRing R] [CommRing P]
  {A B E : Type u} [Ring A] [Ring B] [Ring E] [Algebra R A] [Algebra P E]
  {I : Ideal R} {J : Ideal P} {f : B →+* A} {g : B →+* E}


theorem lower {n m : ℕ} (h : n ≤ m) {x y : A}
    (e : x - y ∈ scalar (I^m) A) : reduce (I^n) A x = reduce (I^n) A y :=
  (reduce_equal _ _ _).mpr (scalar_le (Ideal.pow_le_pow_right h) e)

namespace Close
variable {x : A} {y y' : E} {d : ℕ}

theorem compare (c : Control I f J g d) (n : ℕ) {a b : B}
    (ha : f a - x ∈ scalar (I^(d*n)) A) (hb : f b - x ∈ scalar (I^(d*n)) A) :
    reduce (J^n) E (g a) = reduce (J^n) E (g b) := by
  rw [reduce_equal,←map_sub]
  apply c.2
  rw [map_sub,←reduce_equal]
  exact (lower le_rfl ha).trans (lower le_rfl hb).symm

theorem single [IsHausdorff J E] (c : Control I f J g d)
    (h : Close I f J g x y) (k : Close I f J g x y') : y = y' := by
  apply (IsHausdorff.eq_iff_smodEq (I:=J)).mpr
  intro n
  obtain ⟨a,ha,ea⟩ := h (d*n)
  obtain ⟨b,hb,eb⟩ := k (d*n)
  have l : n ≤ d*n := Nat.le_mul_of_pos_left n c.1
  rw [SModEq.sub_mem,←mem_scalar,←reduce_equal]
  exact (lower l ea).symm.trans ((compare c n ha hb).trans (lower l eb))

theorem exists_limit [IsPrecomplete J E] (dense : DenseImage I f)
    (c : Control I f J g d) (x : A) : ∃ y, Close I f J g x y := by
  choose a ha using fun n => dense (d*n) x
  have coh : ∀ {m n : ℕ}, m ≤ n →
      g (a m) ≡ g (a n) [SMOD (J^m • ⊤ : Submodule P E)] := by
    intro m n h
    rw [SModEq.sub_mem,←mem_scalar,←reduce_equal]
    exact compare c m (ha m) (scalar_le (Ideal.pow_le_pow_right (Nat.mul_le_mul_left d h)) (ha n))
  obtain ⟨y,hy⟩ := IsPrecomplete.prec (I:=J) (M:=E) inferInstance (f:=fun n => g (a n)) coh
  refine ⟨y,fun n => ⟨a n,?_,?_⟩⟩
  · exact scalar_le (Ideal.pow_le_pow_right (Nat.le_mul_of_pos_left n c.1)) (ha n)
  · exact (SModEq.sub_mem.mp (hy n))

end Close
#print axioms Close.single
#print axioms Close.exists_limit
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

