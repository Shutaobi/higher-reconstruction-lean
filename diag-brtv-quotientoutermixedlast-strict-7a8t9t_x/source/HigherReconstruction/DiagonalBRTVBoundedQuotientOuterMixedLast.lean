import HigherReconstruction.DiagonalBRTVBoundedQuotientOuterMixedPair

/-! Cancellation of the remaining right-hand δf terms after removing the
outer contraction. Both orders are evaluated on the actual native faces. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient

open scoped TensorProduct
open BoundedCoh

universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

private abbrev S (t : ℤ) : k := degreeSign k t

private theorem last_coeff (b c : ℤ) :
    S k c * S k (b+c-1) + (S k (c-1) * S k (b-1)) * S k c = 0 := by
  by_cases hb : b % 2 = 0 <;> by_cases hc : c % 2 = 0
  · have hbs : (b-1) % 2 ≠ 0 := by omega
    have hcs : (c-1) % 2 ≠ 0 := by omega
    have hsum : (b+c-1) % 2 ≠ 0 := by omega
    simp [S, degreeSign, hb, hc, hbs, hcs, hsum]
  · have hbs : (b-1) % 2 ≠ 0 := by omega
    have hcs : (c-1) % 2 = 0 := by omega
    have hsum : (b+c-1) % 2 = 0 := by omega
    simp [S, degreeSign, hb, hc, hbs, hcs, hsum]
  · have hbs : (b-1) % 2 = 0 := by omega
    have hcs : (c-1) % 2 ≠ 0 := by omega
    have hsum : (b+c-1) % 2 = 0 := by omega
    simp [S, degreeSign, hb, hc, hbs, hcs, hsum]
  · have hbs : (b-1) % 2 = 0 := by omega
    have hcs : (c-1) % 2 = 0 := by omega
    have hsum : (b+c-1) % 2 ≠ 0 := by omega
    simp [S, degreeSign, hb, hc, hbs, hcs, hsum]

theorem outerMixed_last (q : ℤ) (i j : OneIdx K)
    (g : Homogeneous i.1.val B (q+1-i.2))
    (h : Homogeneous j.1.val i.1.val (i.2+1-j.2)) (f : Homogeneous A j.1.val j.2) :
    S k (q+1-i.2) • inner k K (q+1) j
      (ULift.up (regrade (show (i.2+1-j.2)+(q+1-i.2) = (q+1)+1-j.2 by omega)
          (compose g h)) ⊗ₜ[k] ULift.up f) +
    (S k (q+1-i.2-1) * S k (i.2+1-j.2-1)) •
      outerMergeTwo k K (q+1) (layerIn k K 1 (q+1) (i.1,i.2+1)
        (ULift.up (regrade (show q+1-i.2 = (q+1)+1-(i.2+1) by omega) g) ⊗ₜ[k]
          onePure k K (i.2+1) (j.1,j.2+1)
            (regrade (show i.2+1-j.2 = (i.2+1)+1-(j.2+1) by omega) h)
            (delta j.2 f))) = 0 := by
  rw [inner_pure, outerMergeTwo_read]
  let u := onePure k K ((q+1)+1) (j.1,j.2+1)
    (regrade (show (i.2+1-j.2)+(q+1-i.2) = ((q+1)+1)+1-(j.2+1) by omega)
      (compose g h)) (delta j.2 f)
  have e₁ : ((q+1)+1-j.2)-1 = (i.2+1-j.2)+(q+1-i.2)-1 := by omega
  have e₂ : (q+1)+1-(i.2+1) = q+1-i.2 := by omega
  simp only [compose_regrade_outer_word, compose_regrade_inner_word, regrade_regrade_word,
    smul_smul]
  change (S k (q+1-i.2) * S k (((q+1)+1-j.2)-1)) • u +
    ((S k (q+1-i.2-1) * S k (i.2+1-j.2-1)) * S k ((q+1)+1-(i.2+1))) • u = 0
  rw [congrArg (S k) e₁, congrArg (S k) e₂, ← add_smul, last_coeff, zero_smul]

#print axioms outerMixed_last

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
