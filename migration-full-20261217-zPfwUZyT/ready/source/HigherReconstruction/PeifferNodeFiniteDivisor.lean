import HigherReconstruction.PeifferSingularSupport

/-! # Scalar divisibility across a module-finite algebra

A scalar multiple in the algebra does not in general lift to a scalar
multiple in the source.  The prime-ideal assertion needed for the node
does hold; it follows from a stabilized chain of spans of powers. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Series
universe u
variable {T A : Type u} [CommRing T] [Ring A] [Algebra T A]

theorem power_span (T : Type u) [CommRing T] [Algebra T A] [IsNoetherian T A] (a : A) :
    ∃ n : ℕ, a^n ∈ Submodule.span T {z | ∃ i : ℕ, i < n ∧ z = a^i} := by
  let f : ℕ →o Submodule T A := {
    toFun n := Submodule.span T {z | ∃ i : ℕ, i < n ∧ z = a^i}
    monotone' := by
      intro n m h
      apply Submodule.span_mono
      rintro _ ⟨i,hi,rfl⟩
      exact ⟨i,lt_of_lt_of_le hi h,rfl⟩ }
  obtain ⟨n,hn⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian T A) f
  refine ⟨n,?_⟩
  change a^n ∈ f n
  rw [hn (n+1) (Nat.le_succ _)]
  exact Submodule.subset_span (show a^n ∈ {z | ∃ i : ℕ, i < n+1 ∧ z = a^i} from
    ⟨n,Nat.lt_succ_self n,rfl⟩)

theorem finite_divisor [IsNoetherian T A]
    (P : Ideal T) (hp : P.IsPrime) (h : supportIdeal T A ≤ P)
    {x y : T} (hx : x ∈ P) (a : A) (eq : algebraMap T A y = algebraMap T A x * a) :
    y ∈ P := by
  obtain ⟨n,hn⟩ := power_span T a
  have step (z : A) (hz : z ∈ Submodule.span T {z | ∃ i : ℕ, i < n ∧ z = a^i}) :
      ∃ u ∈ P, algebraMap T A u = algebraMap T A (x^n) * z := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i,hi,rfl⟩ := hz
      refine ⟨x^(n-i)*y^i,P.mul_mem_right _ (P.pow_mem_of_mem hx _ (by omega)),?_⟩
      rw [map_mul,map_pow, map_pow,eq,Commute.mul_pow (Algebra.commutes x a),←mul_assoc,
        ←pow_add,Nat.sub_add_cancel hi.le,map_pow]
    | zero => exact ⟨0,P.zero_mem,by rw [map_zero,mul_zero]⟩
    | add a b _ _ ha hb =>
      obtain ⟨u,hu,e⟩ := ha
      obtain ⟨v,hv,f⟩ := hb
      exact ⟨u+v,P.add_mem hu hv,by rw [map_add,e,f,mul_add]⟩
    | smul c v _ hv =>
      obtain ⟨u,hu,e⟩ := hv
      exact ⟨c*u,P.mul_mem_left c hu,by rw [map_mul,e,Algebra.smul_def,←mul_assoc,
        Algebra.commutes c (algebraMap T A (x^n)),mul_assoc]⟩
  obtain ⟨u,hu,e⟩ := step _ hn
  apply hp.mem_of_pow_mem n
  have h' : y^n-u ∈ P := h (show y^n-u ∈ supportIdeal T A from by
    change algebraMap T A (y^n-u) = 0
    rw [map_sub,e,map_pow,eq,Commute.mul_pow (Algebra.commutes x a),map_pow,sub_self])
  simpa only [sub_add_cancel] using P.add_mem h' hu

#print axioms power_span
#print axioms finite_divisor
end HigherReconstruction.ResidueDual.Series

