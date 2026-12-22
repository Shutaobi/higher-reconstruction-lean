import HigherReconstruction.GKExtended
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Ring.Idempotent

set_option autoImplicit false
noncomputable section

namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction
universe u v
abbrev ClosedFibreVertex22 := Option _root_.HigherReconstruction.D5Contact.Formal.Geometry.Moment.V

/-- Descent of the six named source characters through an epimorphism, without
assuming a residue character on the target, injectivity of q, or a Wedderburn
classification. Only elementwise nilpotence of the joint kernel is used. -/
theorem originalSixCharactersThroughEpi22
    {K D C : Type u} [Field K] [Ring D] [Algebra K D] [Ring C]
    (χ : ClosedFibreVertex22 → D →ₐ[K] K) (e : ClosedFibreVertex22 → D)
    (label : ∀ l i, χ l (e i) = if i = l then 1 else 0)
    (nil : ∀ d : D, (∀ l, χ l d = 0) → IsNilpotent d)
    (q : D →+* C) (onto : Function.Surjective q)
    (idem : ∀ i, IsIdempotentElem (q (e i))) (alive : ∀ i, q (e i) ≠ 0) :
    ∃ c : ClosedFibreVertex22 → C →+* K, ∀ i d, c i (q d) = χ i d := by
  classical
  have kills (i : ClosedFibreVertex22) (x : D) (hx : q x = 0) : χ i x = 0 := by
    by_contra hn
    let z := e i - algebraMap K D (χ i x)⁻¹ * (e i * x * e i)
    have van (l : ClosedFibreVertex22) : χ l z = 0 := by
      by_cases h : i = l
      · subst l
        simp [z, label, hn]
      · simp [z, label, h]
    have read : q z = q (e i) := by simp [z, hx]
    obtain ⟨n, hpow⟩ := nil z van
    have hn1 : z ^ (n+1) = 0 := by rw [pow_succ, hpow, zero_mul]
    have dead : q (e i) ^ (n+1) = 0 := calc
      _ = q (z ^ (n+1)) := by rw [map_pow, read]
      _ = 0 := (congrArg q hn1).trans (map_zero q)
    exact alive i (((idem i).pow_succ_eq n).symm.trans dead)
  have each (i : ClosedFibreVertex22) : ∃ c : C →+* K, ∀ d, c (q d) = χ i d := by
    let b : (D ⧸ RingHom.ker q) ≃+* C := RingHom.quotientKerEquivOfSurjective onto
    let t := Ideal.Quotient.lift (RingHom.ker q) (χ i).toRingHom
      (fun x hx => kills i x (RingHom.mem_ker.mp hx))
    refine ⟨t.comp b.symm.toRingHom, ?_⟩
    intro d
    change t (b.symm (q d)) = χ i d
    have hb : b (Ideal.Quotient.mk (RingHom.ker q) d) = q d :=
      RingHom.quotientKerEquivOfSurjective_apply_mk onto d
    exact (congrArg t ((congrArg b.symm hb).symm.trans (b.symm_apply_apply _))).trans rfl
  exact ⟨fun i => (each i).choose, fun i => (each i).choose_spec⟩

#print axioms originalSixCharactersThroughEpi22
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction
end
