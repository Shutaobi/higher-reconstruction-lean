import HigherReconstruction.HHPeriodFunctor

/-!
# Shifts of one fixed homogeneous endomorphism

No Ore or centrality hypothesis is used. Only successive powers of one
element are formed, and we retain the formula for their degrees.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z

theorem next_degree (s : ℤ) (n : ℕ) : (n:ℤ)*s+s=(((n+1:ℕ):ℤ)*s) := by
  rw [Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]

theorem arbitrarily_negative {s : ℤ} (hs : s < 0) (N : ℤ) :
    ∃ m : ℕ, 0 < m ∧ (m:ℤ)*s ≤ N := by
  have h (n : ℕ) : (n:ℤ)*s ≤ -(n:ℤ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← next_degree]
      omega
  exact ⟨(-N).toNat+1,by omega,(h _).trans (by omega)⟩

namespace Cat
variable {O : Type v} (C : Cat.{u} O) {X Y Z T : O}

def pow (a : C.Hom X X) : ℕ → C.Hom X X
  | 0 => C.one X
  | n+1 => C.mul (pow a n) a

theorem pow_mem {a : C.Hom X X} {s : ℤ} (h : a ∈ C.W X X s) (n : ℕ) :
    C.pow a n ∈ C.W X X ((n:ℤ)*s) := by
  induction n with
  | zero => simpa only [Int.natCast_zero,Int.zero_mul,pow] using C.one_mem X
  | succ n ih => exact C.mul_mem' ih h (next_degree _ _)

namespace Iso
variable {C} {s : ℤ}

def pow (a : C.Iso X X s) : (n : ℕ) → C.Iso X X ((n:ℤ)*s)
  | 0 => ⟨C.one X,C.one X,by simp only [Int.natCast_zero,Int.zero_mul]; exact C.one_mem X,
      by simp only [Int.natCast_zero,Int.zero_mul,Int.neg_zero]; exact C.one_mem X,
      C.one_mul _,C.one_mul _⟩
  | n+1 => (a.pow n).comp a (next_degree s n)

theorem pow_hom (a : C.Iso X X s) (n : ℕ) :
    (a.pow n).hom = C.pow a.hom n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun x => C.mul x a.hom) ih

end Iso
end Cat

namespace Cat.Functor
variable {O : Type v} {U : Type w} {C : Cat.{u} O} {D : Cat.{u} U} {f : O → U}
  (F : Functor C D f) {X Y Z T : O}

theorem pow (a : C.Hom X X) (n : ℕ) :
    F.map (C.pow a n) = D.pow (F.map a) n := by
  induction n with
  | zero => exact F.one _
  | succ n ih => exact (F.mul _ _).trans (congrArg (fun x => D.mul x (F.map a)) ih)

theorem pow_iso {s : ℤ} {a : C.Hom X X} (u : D.Iso (f X) (f X) s)
    (eq : u.hom = F.map a) (n : ℕ) :
    (u.pow n).hom = F.map (C.pow a n) := by rw [u.pow_hom,eq,F.pow]

end Cat.Functor

end HigherReconstruction.Periodic
