import HigherReconstruction.D5GeoSupport
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Direct finite spanning argument for an infinitesimal section

If every element differs from a base scalar by a linear combination
of three nilpotent elements, their bounded products span as a module.
No Noetherian or completeness hypotheses are needed for this lemma.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry




namespace Box
variable {U : Type*} [CommRing U] (a b c : U)

def term (i j k : ℕ) : U := a^i * b^j * c^k

def box (m n p : ℕ) (q : Fin m × Fin n × Fin p) : U :=
  term a b c q.1 q.2.1 q.2.2

theorem vanish {m n p : ℕ} (ha : a^m = 0) (hb : b^n = 0) (hc : c^p = 0)
    {i j k : ℕ} (h : ¬(i < m ∧ j < n ∧ k < p)) :
    term a b c i j k = 0 := by
  unfold term
  by_cases hi : i < m
  · by_cases hj : j < n
    · have hk : p ≤ k := by omega
      rw [pow_eq_zero_of_le hk hc,mul_zero]
    · rw [pow_eq_zero_of_le (le_of_not_gt hj) hb,mul_zero,zero_mul]
  · rw [pow_eq_zero_of_le (le_of_not_gt hi) ha,zero_mul,zero_mul]

variable (B : Type*) [CommRing B] [Algebra B U]

def Decompose : Prop :=
  ∀ q : U, ∃ (r : B) (l s t : U), q = algebraMap B U r + a*l + b*s + c*t

theorem spans (D : Decompose a b c B)
    {m n p : ℕ} (ha : a^m = 0) (hb : b^n = 0) (hc : c^p = 0)
    (d i j k : ℕ) (q : U) (h : m+n+p ≤ d+i+j+k) :
    term a b c i j k * q ∈ Submodule.span B (Set.range (box a b c m n p)) := by
  let W := Submodule.span B (Set.range (box a b c m n p))
  change _ ∈ W
  induction d generalizing i j k q with
  | zero =>
      rw [vanish a b c ha hb hc (by omega),zero_mul]
      exact W.zero_mem
  | succ d ih =>
      by_cases ht : i < m ∧ j < n ∧ k < p
      · have base : term a b c i j k ∈ W := Submodule.subset_span
          ⟨(⟨i,ht.1⟩,⟨j,ht.2.1⟩,⟨k,ht.2.2⟩),rfl⟩
        obtain ⟨r,l,s,t,e⟩ := D q
        have ee : term a b c i j k * q =
            r • term a b c i j k + term a b c (i+1) j k*l +
              term a b c i (j+1) k*s + term a b c i j (k+1)*t := by
          rw [e,Algebra.smul_def]
          simp only [term,pow_succ]
          ring
        rw [ee]
        exact W.add_mem (W.add_mem (W.add_mem (W.smul_mem _ base)
          (ih _ _ _ l (by omega))) (ih _ _ _ s (by omega))) (ih _ _ _ t (by omega))
      · rw [vanish a b c ha hb hc ht,zero_mul]
        exact W.zero_mem

theorem finite (D : Decompose a b c B)
    (ha : IsNilpotent a) (hb : IsNilpotent b) (hc : IsNilpotent c) :
    Module.Finite B U := by
  obtain ⟨m,hm⟩ := ha
  obtain ⟨n,hn⟩ := hb
  obtain ⟨p,hp⟩ := hc
  have W : Submodule.span B (Set.range (box a b c m n p)) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro q
    simpa only [term,pow_zero,one_mul] using
      spans a b c B D hm hn hp (m+n+p) 0 0 0 q (by omega)
  rw [Module.finite_def,← W]
  exact Submodule.fg_span (Set.finite_range _)

end Box

end HigherReconstruction.D5Contact.Formal.Geometry
