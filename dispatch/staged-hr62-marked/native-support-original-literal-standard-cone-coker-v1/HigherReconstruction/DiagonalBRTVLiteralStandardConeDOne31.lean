import HigherReconstruction.DiagonalBRTVLiteralStandardConeParts31
import HigherReconstruction.DiagonalBRTVLiteralBlockCokerMaps31

/-! Exact d₁ coordinates of the same actual literal cone. The source
row's negative d₀ and the unchanged original f₀ appear in the
very block map used by the ordinary Coker sequence. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2.Factor
universe u
variable {A : Type u} [CommRing A] {f : A} (Q T : Factor A f)

def literalEvenMatrixPart31 (g : Matrix T.size.idx Q.size.idx A)
    (hg : g ∈ Q.size.entries T.size A 0) (i : ℤ) :
    Q.size.part A i →ₗ[A] T.size.part A i :=
  (g.mulVecLin.domRestrict (Q.size.part A i)).codRestrict _ (by
    intro x a ha
    change ∑ b, g a b * x.val b=0
    apply Finset.sum_eq_zero
    intro b _
    by_cases hp : 2*((i+Q.size.w b)/2)=i+Q.size.w b
    · rw [(Q.size.parity T.size A g 0).mp hg a b (by omega),zero_mul]
    · rw [x.property b hp,mul_zero])

theorem literalConeFactor_d₁_block31 {g : Matrix T.size.idx Q.size.idx A}
    (h : g ∈ Q.size.entries T.size A 0) (hg : T.D*g=g*Q.D)
    (x : (literalConeFactor31 Q T g h hg).size.part A (-1)) :
    literalConePartsEquiv31 Q T 0 (-1) (by decide) ((literalConeFactor31 Q T g h hg).d₁ x) =
      BlockCoker31.block31 T.d₁ (-Q.d₀) (literalEvenMatrixPart31 Q T g h 0)
        (literalConePartsEquiv31 Q T (-1) 0 (by decide) x) := by
  apply Prod.ext
  · apply Subtype.ext
    funext a
    change (Matrix.fromBlocks T.D g 0 (-Q.D)).mulVec x.val (Sum.inl a) =
      T.D.mulVec (fun b => x.val (Sum.inl b)) a + g.mulVec (fun b => x.val (Sum.inr b)) a
    simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Matrix.fromBlocks]
  · apply Subtype.ext
    funext a
    change (Matrix.fromBlocks T.D g 0 (-Q.D)).mulVec x.val (Sum.inr a) =
       -(Q.D.mulVec (fun b => x.val (Sum.inr b)) a)
    simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Matrix.fromBlocks,Finset.sum_neg_distrib]

theorem literalEvenToOdd_injective31 (h : Function.Injective (fun a : A => f*a)) :
    Function.Injective Q.d₀ := by
  intro a b e
  have e' : f • a=f • b := (Q.even a).symm.trans ((congrArg Q.d₁ e).trans (Q.even b))
  apply Subtype.ext
  funext i
  apply h
  exact congrArg (fun v : Q.size.part A 0 => v.val i) e'

theorem literalConeLowerBlock_injective31 (h : Function.Injective (fun a : A => f*a)) :
    Function.Injective (-Q.d₀) := by
  intro a b e
  apply literalEvenToOdd_injective31 Q h
  simpa only [LinearMap.neg_apply,neg_neg] using congrArg Neg.neg e

#print axioms literalEvenMatrixPart31
#print axioms literalConeFactor_d₁_block31
#print axioms literalEvenToOdd_injective31
#print axioms literalConeLowerBlock_injective31
end HigherReconstruction.PointRecovery.Morita.Z2.Factor
end
