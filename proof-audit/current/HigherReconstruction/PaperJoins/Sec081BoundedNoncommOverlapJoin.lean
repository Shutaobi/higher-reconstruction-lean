import HigherReconstruction.PaperJoins.Sec081NonflatCechBoundedDescent

/-! The two overlap restrictions are algebra homomorphisms, but their
difference, the degree-zero Cech differential, is only linear. -/
open scoped TensorProduct

namespace HigherReconstruction.FiniteCechArc

section
variable {R E V : Type*} [CommRing R] [Ring E] [Ring V] [Algebra R E] [Algebra R V]

private def matchingKer (l r : E →ₐ[R] V) :
    (AlgHom.equalizer (R := R) l r) ≃ₗ[R] (LinearMap.ker (l.toLinearMap - r.toLinearMap)) where
  toFun x := ⟨x.val, by
    change l x.val - r x.val = 0
    exact sub_eq_zero.mpr x.property⟩
  invFun x := ⟨x.val, by
    change l x.val = r x.val
    exact sub_eq_zero.mp x.property⟩
  left_inv x := Subtype.ext rfl
  right_inv x := Subtype.ext rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (B : Type*) [CommRing B] [Algebra R B]

/-- Restriction after the given base change, keeping the tensor factor on the left. -/
noncomputable def overlapMap (u : E →ₐ[R] V) : B ⊗[R] E →ₐ[B] B ⊗[R] V :=
  Algebra.TensorProduct.map (AlgHom.id B B) u

variable (l r : E →ₐ[R] V)

private theorem overlapDifference (y : B ⊗[R] E) :
    (l.toLinearMap - r.toLinearMap).lTensor B y =
      overlapMap B l y - overlapMap B r y := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul b x =>
    change b ⊗ₜ[R] (l x - r x) = b ⊗ₜ[R] l x - b ⊗ₜ[R] r x
    rw [TensorProduct.tmul_sub]
  | add y z hy hz =>
    simp only [map_add, hy, hz]
    abel

/-- Defined on the original matching tuples by the actual coefficient map. -/
noncomputable def overlapPush :
    B ⊗[R] (AlgHom.equalizer (R := R) l r) →ₐ[B]
      (AlgHom.equalizer (R := B) (overlapMap B l) (overlapMap B r)) := by
  let j := overlapMap B (AlgHom.equalizer (R := R) l r).val
  refine j.codRestrict _ ?_
  intro t
  change overlapMap B l (j t) = overlapMap B r (j t)
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul b x =>
    change b ⊗ₜ[R] l x.val = b ⊗ₜ[R] r x.val
    exact congrArg (fun v : V => b ⊗ₜ[R] v) x.property
  | add x y hx hy => simp only [map_add, hx, hy]

/- kread and onPure are precisely boundedH0 and boundedH0_tmul, not
an algebra isomorphism or even a comparison of the matching algebras. -/
variable (kread : B ⊗[R] (LinearMap.ker (l.toLinearMap - r.toLinearMap)) ≃ₗ[R]
      (LinearMap.ker ((l.toLinearMap - r.toLinearMap).lTensor B)))
  (onPure : ∀ (b : B) (z : (LinearMap.ker (l.toLinearMap - r.toLinearMap))),
      (kread (b ⊗ₜ[R] z)).val = b ⊗ₜ[R] (z : E))

include kread onPure

private theorem overlapPush_bijective : Function.Bijective (overlapPush B l r) := by
  let w := ((matchingKer l r).lTensor B).trans kread
  have compare (t : B ⊗[R] (AlgHom.equalizer (R := R) l r)) :
      (overlapPush B l r t).val = (w t).val := by
    induction t using TensorProduct.induction_on with
    | zero =>
      exact (congrArg Subtype.val (map_zero (overlapPush B l r))).trans
        (congrArg Subtype.val (map_zero w)).symm
    | tmul b z =>
      change b ⊗ₜ[R] (z : E) = (kread (b ⊗ₜ[R] matchingKer l r z)).val
      exact (onPure b (matchingKer l r z)).symm
    | add x y hx hy =>
      exact (congrArg Subtype.val (map_add (overlapPush B l r) x y)).trans
        ((congrArg₂ (· + ·) hx hy).trans (congrArg Subtype.val (map_add w x y)).symm)
  constructor
  · intro x y h
    apply w.injective
    exact Subtype.ext ((compare x).symm.trans ((congrArg Subtype.val h).trans (compare y)))
  · intro y
    let z : (LinearMap.ker ((l.toLinearMap - r.toLinearMap).lTensor B)) := ⟨y.val, by
      change (l.toLinearMap - r.toLinearMap).lTensor B y.val = 0
      rw [overlapDifference B l r]
      exact sub_eq_zero.mpr y.property⟩
    obtain ⟨x, hx⟩ := w.surjective z
    exact ⟨x, Subtype.ext ((compare x).trans (congrArg Subtype.val hx))⟩

/-- Arbitrary base change of the actual noncommutative ring of matching
endomorphisms of a bounded acyclic tail, using its canonical H0 calculation. -/
noncomputable def overlapSpec :
    B ⊗[R] (AlgHom.equalizer (R := R) l r) ≃ₐ[B]
      (AlgHom.equalizer (R := B) (overlapMap B l) (overlapMap B r)) :=
  AlgEquiv.ofBijective (overlapPush B l r) (overlapPush_bijective B l r kread onPure)

/-- In particular with b=1 and z the actual tuple of the free-summand
projector, this is the element read on every chart. -/
theorem overlapSpec_tmul (b : B) (z : AlgHom.equalizer (R := R) l r) :
    (overlapSpec B l r kread onPure (b ⊗ₜ[R] z)).val = b ⊗ₜ[R] (z : E) := rfl

#print axioms overlapPush
#print axioms overlapSpec
#print axioms overlapSpec_tmul
end
end HigherReconstruction.FiniteCechArc

namespace HigherReconstruction.FiniteCechArc

section BoundedMatching
variable {R : Type*} [CommRing R] (C : ℕ → Type*) [∀ n, Ring (C n)]
  [∀ n, Algebra R (C n)] (d : ∀ n, C n →ₗ[R] C (n+1)) (N : ℕ)
  (terms : ∀ n, n ≤ N → Module.Flat R (C n)) (last : d N = 0)
  (tail : ∀ n, n < N → Function.Exact (d n) (d (n+1)))
  (B : Type*) [CommRing B] [Algebra R B] (l r : C 0 →ₐ[R] C 1)
  (first : d 0 = l.toLinearMap - r.toLinearMap)

/-- The bounded tail supplies both the kernel comparison and its pure-tensor read.
Only the two face restrictions, not their difference, are algebra maps. -/
noncomputable def boundedOverlap :
    B ⊗[R] (AlgHom.equalizer (R := R) l r) ≃ₐ[B]
      (AlgHom.equalizer (R := B) (overlapMap B l) (overlapMap B r)) := by
  let read (g : C 0 →ₗ[R] C 1) (eg : d 0 = g) :
      {v : B ⊗[R] (LinearMap.ker g) ≃ₗ[R] (LinearMap.ker (g.lTensor B)) //
        ∀ (b : B) (z : LinearMap.ker g), (v (b ⊗ₜ[R] z)).val = b ⊗ₜ[R] (z : C 0)} := by
    subst g
    exact ⟨boundedH0 C d N terms last tail B, boundedH0_tmul C d N terms last tail B⟩
  let v := read _ first
  exact overlapSpec B l r v.val v.property

theorem boundedOverlap_tmul (b : B) (z : AlgHom.equalizer (R := R) l r) :
    (boundedOverlap C d N terms last tail B l r first (b ⊗ₜ[R] z)).val =
      b ⊗ₜ[R] (z : C 0) := rfl

#print axioms boundedOverlap
#print axioms boundedOverlap_tmul
end BoundedMatching
end HigherReconstruction.FiniteCechArc
