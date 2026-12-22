import HigherReconstruction.ContactAdicUnit

/-! Exact descent of an order-raising derivation along the actual
power-ideal quotients. -/

noncomputable section
namespace HigherReconstruction.ContactFormal.Adic

open Ideal
variable {k A : Type*} [Field k] [CommRing A] [Algebra k A] (I : Ideal A)

def barIdeal (n : ℕ) : Ideal (Quot I n) := I.map (Ideal.Quotient.mk (I^n))

theorem barIdeal_pow (n p : ℕ) :
    barIdeal I n ^ p = (I^p).map (Ideal.Quotient.mk (I^n)) := by
  rw [barIdeal, Ideal.map_pow]

theorem cut_mem_barIdeal_pow {n p : ℕ} {x : A} (h : x ∈ I^p) :
    cut (k:=k) I n x ∈ barIdeal I n ^ p := by
  rw [barIdeal_pow]
  exact Ideal.mem_map_of_mem _ h

theorem barIdeal_pow_zero (n : ℕ) : barIdeal I n ^ n = ⊥ := by
  rw [barIdeal_pow, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]

def descend (D : Module.End k A) (n : ℕ) (h : ∀ x ∈ I^n, D x ∈ I^n) : Module.End k (Quot I n) :=
  ((I^n : Submodule A A).restrictScalars k).liftQ ((cut (k:=k) I n).toLinearMap.comp D)
    (fun x hx => LinearMap.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr (h x hx)))

@[simp] theorem descend_cut (D : Module.End k A) (n : ℕ) (h : ∀ x ∈ I^n, D x ∈ I^n) (x : A) :
    descend I D n h (cut (k:=k) I n x) = cut (k:=k) I n (D x) := rfl

theorem descend_leibniz (D : Module.End k A) (n : ℕ) (h : ∀ x ∈ I^n, D x ∈ I^n)
    (d : ∀ x y, D (x*y) = D x*y + x*D y) (x y : Quot I n) :
    descend I D n h (x*y) = descend I D n h x * y + x * descend I D n h y := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
  change descend I D n h (cut (k:=k) I n a * cut (k:=k) I n b) = _
  rw [← map_mul, descend_cut, d, map_add, map_mul, map_mul]
  rfl

theorem descend_raises (D : Module.End k A) (n : ℕ)
    (h : ∀ x ∈ I^n, D x ∈ I^n)
    (raise : ∀ p x, x ∈ I^p → D x ∈ I^(p+1))
    (p : ℕ) (x : Quot I n) (hx : x ∈ barIdeal I n ^ p) :
    descend I D n h x ∈ barIdeal I n ^ (p+1) := by
  rw [barIdeal_pow] at hx
  obtain ⟨a,ha,ha'⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hx
  subst x
  change descend I D n h (cut (k:=k) I n a) ∈ _
  rw [descend_cut]
  exact cut_mem_barIdeal_pow I (raise p a ha)

theorem descend_natural (D : Module.End k A) {m n : ℕ} (e : m ≤ n)
    (hm : ∀ x ∈ I^m, D x ∈ I^m) (hn : ∀ x ∈ I^n, D x ∈ I^n) (x : Quot I n) :
    drop (k:=k) I e (descend I D n hn x) = descend I D m hm (drop (k:=k) I e x) := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  change drop (k:=k) I e (descend I D n hn (cut (k:=k) I n a)) = descend I D m hm (drop (k:=k) I e (cut (k:=k) I n a))
  rw [descend_cut, drop_cut, drop_cut, descend_cut]

#print axioms descend_raises
#print axioms descend_natural
end HigherReconstruction.ContactFormal.Adic
