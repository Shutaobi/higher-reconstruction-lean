import HigherReconstruction.PeifferJetRational

/-! The precise weak finite-affine Nullstellensatz used in frozen §3.2
(lines 1420–1422). This cited input is Stacks, Theorem 10.34.1(1),
Tag 00FV: over an algebraically closed field, a maximal quotient of a
finite polynomial algebra has residue field the ground field. Hence a
proper ideal admits a rational zero. No strong radical formula is used. -/
noncomputable section
namespace HigherReconstruction.ContactDescent
open MvPolynomial Moser.AffineZariski
universe u v
variable {k : Type u} [Field k]

def FiniteAffineRationalPoints32 (k : Type u) [Field k] : Prop :=
  ∀ (I : Type) [Finite I] (J : Ideal (MvPolynomial I k)), J ≠ ⊤ →
    (zeroSet (J : Set (MvPolynomial I k))).Nonempty

theorem affinePoint_of_exact_extension32 (weak : FiniteAffineRationalPoints32 k)
    {I : Type} [Finite I] {K : Type v} [Field K] [Algebra k K]
    (P : Set (MvPolynomial I k)) (x : I → K)
    (hx : ∀ p ∈ P, aeval (R:=k) x p = 0) : (zeroSet P).Nonempty := by
  have hker : Ideal.span P ≤ RingHom.ker ((aeval (R:=k) x).toRingHom) := by
    rw [Ideal.span_le]
    exact hx
  have hproper : Ideal.span P ≠ ⊤ := by
    intro e
    have h1 : (1 : MvPolynomial I k) ∈ Ideal.span P :=
      e.symm ▸ (show (1 : MvPolynomial I k) ∈ (⊤ : Ideal (MvPolynomial I k)) from
        Submodule.mem_top)
    have hz : aeval (R:=k) x (1 : MvPolynomial I k) = 0 := hker h1
    exact (one_ne_zero : (1 : K) ≠ 0) ((map_one (aeval (R:=k) x)).symm.trans hz)
  obtain ⟨z,hz⟩ := weak I (Ideal.span P) hproper
  exact ⟨z,fun p hp => hz p (Ideal.subset_span hp)⟩

namespace Frame
variable {A : Type v} [CommRing A] [Algebra k A]
variable {ι : Type} [Fintype ι] (b : Module.Basis ι k A)
universe w z
variable {K : Type w} [Field K] [Algebra k K] {B : Type z}
variable [CommRing B] [Algebra K B]
variable (c : Module.Basis ι K B) (j : A →+* B)
variable (hr : ∀ (x : A) (i : ι), c.repr (j x) i = algebraMap k K (b.repr x i))
variable (hb : ∀ i, j (b i) = c i)

include hr hb in
theorem rational_of_finiteAffine32 (weak : FiniteAffineRationalPoints32 k) (f t : A)
    (h : ∃ g : group K B, g.val (j f) = j t) : ∃ g : group k A, g.val f = t := by
  obtain ⟨g,hg⟩ := h
  have s := (system_eval b c (algebraMap k K) j hr hb (code c g) f t).mpr
    ((valid_iff _ _ _ _).mpr ⟨g,hg,rfl⟩)
  have a : ∀ p ∈ system b f t, MvPolynomial.aeval (R:=k) (code c g) p = 0 := by
    intro p hp
    rw [aeval_eq_eval₂Hom]
    exact s p hp
  obtain ⟨y,hy⟩ := affinePoint_of_exact_extension32 weak (system b f t) (code c g) a
  rw [← closed b f t] at hy
  obtain ⟨j₀,hj₀,_⟩ := hy
  exact ⟨j₀,hj₀⟩

#print axioms rational_of_finiteAffine32
end Frame
#print axioms affinePoint_of_exact_extension32
end HigherReconstruction.ContactDescent
