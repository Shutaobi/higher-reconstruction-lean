import HigherReconstruction.PeifferJetQuotient

/-! # Every contact element preserves all lower kernels
The coordinate ideal is prime. In a positive finite quotient it is
exactly the nilradical, so every normalized algebra automorphism
preserves it, hence its powers. This also proves descent at order 0. -/
noncomputable section
namespace HigherReconstruction.ContactDescent
universe u v w z
variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
set_option maxHeartbeats 950000
set_option maxRecDepth 3200

open ContactFormal.Adic
variable (I : Ideal A) {m n r : ℕ}

theorem cut_zero {x : A} : cut (k:=k) I n x = 0 ↔ x ∈ I^n :=
  Ideal.Quotient.eq_zero_iff_mem

theorem cut_surjective : Function.Surjective (cut (k:=k) I n) :=
  Ideal.Quotient.mk_surjective

theorem drop_surjective (h : m ≤ n) : Function.Surjective (drop (k:=k) I h) := by
  intro y
  obtain ⟨x,rfl⟩ := cut_surjective (k:=k) I y
  exact ⟨_,drop_cut (k:=k) I h x⟩

theorem drop_comp (h : m ≤ n) (t : n ≤ r) (x : Quot I r) :
    drop (k:=k) I h (drop (k:=k) I t x) = drop (k:=k) I (h.trans t) x := by
  obtain ⟨x,rfl⟩ := cut_surjective (k:=k) I x
  simp only [drop_cut]

theorem power_map {B : Type w} [CommRing B] [Algebra k B] (f g : A →ₐ[k] B)
    (h : I.map f ≤ I.map g) (m : ℕ) : (I^m).map f ≤ (I^m).map g := by
  rw [Ideal.map_pow,Ideal.map_pow]
  exact pow_le_pow_left' h m

variable [I.IsPrime]

theorem preserves_ideal (hn : 0 < n) (e : Quot I n ≃ₐ[k] Quot I n) :
    I.map (e.toAlgHom.comp (cut I n)) ≤ I.map (cut (k:=k) I n) := by
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  change e (cut (k:=k) I n x) ∈ I.map _
  obtain ⟨y,hy⟩ := cut_surjective (k:=k) I (e (cut (k:=k) I n x))
  rw [← hy]
  apply Ideal.mem_map_of_mem
  apply (show I.IsPrime from inferInstance).mem_of_pow_mem n
  apply (show I^n ≤ I by simpa only [pow_one] using
    (Ideal.pow_le_pow_right (I:=I) (show 1 ≤ n from hn)))
  apply (cut_zero (k:=k) I).mp
  rw [map_pow,hy,← map_pow,← map_pow,(cut_zero (k:=k) I).mpr (Ideal.pow_mem_pow hx n),map_zero]

theorem preserves_lower (h : m ≤ n) (e : Quot I n ≃ₐ[k] Quot I n)
    (x : Quot I n) (hx : drop (k:=k) I h x = 0) :
    drop (k:=k) I h (e x) = 0 := by
  by_cases hn : 0 < n
  · obtain ⟨a,rfl⟩ := cut_surjective (k:=k) I x
    rw [drop_cut] at hx
    have key : e (cut (k:=k) I n a) ∈ (I^m).map (cut (k:=k) I n) :=
      power_map I _ _ (preserves_ideal I hn e) m
        (Ideal.mem_map_of_mem _ ((cut_zero (k:=k) I).mp hx))
    obtain ⟨b,hb,eq⟩ := (Ideal.mem_map_iff_of_surjective _ (cut_surjective I)).mp key
    rw [← eq,drop_cut]
    exact (cut_zero I).mpr hb
  · obtain ⟨a,ha⟩ := cut_surjective (k:=k) I (e x)
    rw [← ha,drop_cut,cut_zero,show m = 0 by omega,pow_zero,Ideal.one_eq_top]
    exact Submodule.mem_top

theorem preserves_weight (h : m ≤ n) (g : group k (Quot I n)) :
    Element.Preserves (drop (k:=k) I h) g := by
  intro x hx
  rw [← Element.action g,map_mul,preserves_lower I h _ x hx,zero_mul]

#print axioms preserves_weight
end HigherReconstruction.ContactDescent

