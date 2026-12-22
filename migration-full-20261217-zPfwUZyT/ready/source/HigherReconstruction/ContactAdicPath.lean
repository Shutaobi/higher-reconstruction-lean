import HigherReconstruction.ContactAdicCanonical

/-! Pull the finite backward contact construction through the actual
power-ideal tower of an adically complete ring. -/

noncomputable section
namespace HigherReconstruction.ContactFormal.Adic
open Ideal Finset Finset.Nat
open HigherReconstruction.Moser.FormalFlow

variable {k A : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A] (I : Ideal A)

-- "Polynomial at each order" is the exact parameter condition for a
-- compatible formal path, not uniform finite degree in the completion.
structure Path (x y : A) where
  D : ℕ → Module.End k A
  b : ℕ → A
  v : ℕ → A
  d : ℕ → ℕ
  M : ℕ → ℕ
  derivation : ∀ j p q, D j (p*q) = D j p*q + p*D j q
  raise : ∀ j p a, a ∈ I^p → D j a ∈ I^(p+1)
  bsmall : ∀ j, b j ∈ I
  Dpoly : ∀ n j, d n < j → ∀ a, D j a ∈ I^n
  bpoly : ∀ n j, d n < j → b j ∈ I^n
  vpoly : ∀ n j, M n < j → v j ∈ I^n
  ode : HigherReconstruction.Moser.FormalFlow.deriv (k:=k) v = binConv evalPair (twisted D b) v
  zero : v 0 = y
  one : ∀ n, valueAtOne (fun j => cut (k:=k) I n (v j)) (M n) = cut (k:=k) I n x

namespace Path
variable {I} {x y : A} (P : Path (k:=k) I x y)

def Dcut (n j : ℕ) : Module.End k (Quot I n) :=
  descend I (P.D j) n (fun a ha => Ideal.pow_le_pow_right (Nat.le_succ n) (P.raise j n a ha))

def bcut (n j : ℕ) : Quot I n := cut (k:=k) I n (P.b j)

def vcut (n j : ℕ) : Quot I n := cut (k:=k) I n (P.v j)

def Lcut (n : ℕ) : ℕ → Module.End k (Quot I n) := twisted (P.Dcut n) (P.bcut n)

omit [CharZero k] in
@[simp] theorem Dcut_apply (n j : ℕ) (a : A) :
    P.Dcut n j (cut (k:=k) I n a) = cut (k:=k) I n (P.D j a) := rfl

omit [CharZero k] in
@[simp] theorem Lcut_apply (n j : ℕ) (a : A) :
    P.Lcut n j (cut (k:=k) I n a) = cut (k:=k) I n (twisted P.D P.b j a) := by
  simp only [Lcut, bcut, twisted, LinearMap.add_apply, LinearMap.mulLeft_apply,
    Dcut_apply, map_add, map_mul]

omit [CharZero k] in
theorem Dcut_poly (n j : ℕ) (hj : P.d n < j) : P.Dcut n j = 0 := by
  apply LinearMap.ext
  intro x
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  change P.Dcut n j (cut (k:=k) I n a) = 0
  rw [Dcut_apply]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (P.Dpoly n j hj a)

omit [CharZero k] in
theorem bcut_poly (n j : ℕ) (hj : P.d n < j) : P.bcut n j = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (P.bpoly n j hj)

omit [CharZero k] in
theorem vcut_poly (n j : ℕ) (hj : P.M n < j) : P.vcut n j = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (P.vpoly n j hj)

omit [CharZero k] in
theorem Dcut_raises (n j p : ℕ) (a : Quot I n) (ha : a ∈ barIdeal I n ^ p) :
    P.Dcut n j a ∈ barIdeal I n ^ (p+1) :=
  descend_raises I _ _ _ (P.raise j) p a ha

omit [CharZero k] in
theorem Lcut_poly (n j : ℕ) (hj : P.d n < j) : P.Lcut n j = 0 := by
  simp [Lcut, twisted, P.Dcut_poly n j hj, P.bcut_poly n j hj]

omit [CharZero k] in
theorem Lcut_raises (n j p : ℕ) (a : Quot I n) (ha : a ∈ barIdeal I n ^ p) :
    P.Lcut n j a ∈ barIdeal I n ^ (p+1) := by
  change P.Dcut n j a + P.bcut n j * a ∈ _
  apply (barIdeal I n ^ (p+1)).add_mem (P.Dcut_raises n j p a ha)
  rw [pow_succ']
  exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ (P.bsmall j)) ha

omit [CharZero k] in
theorem Dcut_derivation (n j : ℕ) (a b : Quot I n) :
    P.Dcut n j (a*b) = P.Dcut n j a*b + a*P.Dcut n j b :=
  descend_leibniz I _ _ _ (P.derivation j) a b

omit [CharZero k] in
theorem ode_cut (n : ℕ) :
    HigherReconstruction.Moser.FormalFlow.deriv (k:=k) (P.vcut n) =
      binConv evalPair (P.Lcut n) (P.vcut n) := by
  funext s
  unfold HigherReconstruction.Moser.FormalFlow.deriv binConv
  change ((s+1 : ℕ) : k) • cut (k:=k) I n (P.v (s+1)) =
    ∑ q ∈ antidiagonal s, P.Lcut n q.1 (cut (k:=k) I n (P.v q.2))
  simp only [Lcut_apply, ← map_sum, ← map_smul]
  exact congrArg (cut (k:=k) I n) (congrFun P.ode s)

omit [CharZero k] in
theorem Dcut_natural {m n : ℕ} (h : m ≤ n) (j : ℕ) (a : Quot I n) :
    drop (k:=k) I h (P.Dcut n j a) = P.Dcut m j (drop (k:=k) I h a) :=
  descend_natural I _ h _ _ a

omit [CharZero k] in
theorem Lcut_natural {m n : ℕ} (h : m ≤ n) (j : ℕ) (a : Quot I n) :
    drop (k:=k) I h (P.Lcut n j a) = P.Lcut m j (drop (k:=k) I h a) := by
  obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective a
  change drop (k:=k) I h (P.Lcut n j (cut (k:=k) I n u)) = _
  simp only [Lcut_apply, drop_cut]
  rfl

end Path
#print axioms Path.ode_cut
#print axioms Path.Lcut_natural
end HigherReconstruction.ContactFormal.Adic
