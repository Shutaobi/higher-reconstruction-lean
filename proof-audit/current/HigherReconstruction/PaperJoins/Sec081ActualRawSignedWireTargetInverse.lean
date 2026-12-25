import HigherReconstruction.PaperJoins.Sec081ActualRawSignedWireTargetMap

/-! The actual coordinate map from the preceding module has the expected
literal generator reads; its inverse uses the reciprocal scalar, the
inverse signed permutation and the same product sign. This establishes
the change of coordinates on the literal *target* hypersurface. It
does not assert that different simultaneous-resolution chambers coincide. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMFiveRootPolynomial
open KMOverlap.UniversalSixth.HROriginalWireBase
set_option autoImplicit false
open scoped BigOperators
universe u
variable (K : Type u) [Field K]
variable (c ι : K) (f : Equiv.Perm (Fin 5)) (e : Fin 5 → ℤ)

theorem actualD5RawSignedWireGroundRead81 (a : K) :
    actualD5RawSignedWireChange81 K c ι f e (actualD5RawGround81 K a)=
      actualD5RawGround81 K a := by
  simp only [actualD5RawSignedWireChange81,actualD5RawGround81,RingHom.comp_apply,
    actualD5LiteralWireRead81,actualD5LiteralWireCoeffRead81,
    MvPolynomial.eval₂Hom_C]
  all_goals rfl

theorem actualD5RawSignedWireRootRead81 (j : Fin 5) :
    actualD5RawSignedWireChange81 K c ι f e (actualD5LiteralWireRoots81 K j)=
      actualD5RawGround81 K c * (e j:Raw K)*actualD5LiteralWireRoots81 K (f j) := by
  simp only [actualD5RawSignedWireChange81,actualD5LiteralWireRead81,
    actualD5LiteralWireCoeffRead81,actualD5LiteralWireRoots81,root,
    MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X',actualD5SignedScaleRoots81]

theorem actualD5RawSignedWireZInnerRead81 :
    actualD5RawSignedWireChange81 K c ι f e
      (MvPolynomial.C (KMOverlap.UniversalSixth.HROriginalWireBase.z K)) =
      (actualD5RawGround81 K c)^2* MvPolynomial.C (KMOverlap.UniversalSixth.HROriginalWireBase.z K) := by
  simp only [actualD5RawSignedWireChange81,actualD5LiteralWireRead81,
    actualD5LiteralWireCoeffRead81,actualD5LiteralWireY81,
    MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X',KMOverlap.UniversalSixth.HROriginalWireBase.z]
  ring

theorem actualD5RawSignedWireXRead81 (hi : ι^2=-1) :
    actualD5RawSignedWireChange81 K c ι f e (x K) =
      (actualD5RawGround81 K c)^4*x K := by
  simp only [actualD5RawSignedWireChange81,actualD5LiteralWireRead81,
    actualD5LiteralWireX81,MvPolynomial.eval₂Hom_X',x]
  calc
    _ = -(actualD5RawGround81 K ι)^2 *
        ((actualD5RawGround81 K c)^4 * MvPolynomial.X false) := by ring
    _ = _ := by rw [actualD5RawGroundISquared81 K ι hi]; ring

theorem actualD5RawSignedWireYOuterRead81 :
    actualD5RawSignedWireChange81 K c ι f e (y K) =
      actualD5SignProduct81 (R:=Raw K) e * (actualD5RawGround81 K c)^3*y K := by
  simp only [actualD5RawSignedWireChange81,actualD5LiteralWireRead81,
    actualD5LiteralWireZ81,MvPolynomial.eval₂Hom_X',y]
  ring

def actualD5InverseWireSigns81 (f : Equiv.Perm (Fin 5)) (e : Fin 5 → ℤ) :
    Fin 5 → ℤ := fun i => e (f.symm i)

theorem actualD5InverseWireSignProduct81 :
    actualD5SignProduct81 (R:=Raw K) (actualD5InverseWireSigns81 f e)=
      actualD5SignProduct81 (R:=Raw K) e := by
  unfold actualD5SignProduct81 actualD5InverseWireSigns81
  exact Fintype.prod_equiv f.symm (fun i => (e (f.symm i):Raw K))
    (fun i => (e i:Raw K)) (fun _ => rfl)

private theorem actualD5RawWireChangeSignProductRead81 (a : Fin 5 → ℤ) :
    actualD5RawSignedWireChange81 K c ι f e (actualD5SignProduct81 (R:=Raw K) a)=
      actualD5SignProduct81 (R:=Raw K) a := by
  unfold actualD5SignProduct81
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact map_intCast _ _

private theorem actualD5RawGroundInvMul81 (hc : c≠0) :
    actualD5RawGround81 K c⁻¹*actualD5RawGround81 K c=1 := by
  rw [← map_mul,inv_mul_cancel₀ hc,map_one]

/-- The normalizer gives an actual invertible polynomial coordinate
substitution, checked generator-by-generator in the literal raw ring. -/
theorem actualD5RawWireChangeCompInverse81
    (hs : ∀ i,e i=1 ∨ e i= -1) (hc : c≠0) (hi : ι^2=-1) :
    (actualD5RawSignedWireChange81 K c ι f e).comp
      (actualD5RawSignedWireChange81 K c⁻¹ ι f.symm (actualD5InverseWireSigns81 f e)) =
        RingHom.id (Raw K) := by
  classical
  let g := actualD5RawSignedWireChange81 K c ι f e
  let h := actualD5RawSignedWireChange81 K c⁻¹ ι f.symm (actualD5InverseWireSigns81 f e)
  let v := actualD5RawGround81 K c
  let w := actualD5RawGround81 K c⁻¹
  have hvw : w*v=1 := actualD5RawGroundInvMul81 K c hc
  have hpows (n : ℕ) : w^n*v^n=1 := by rw [←mul_pow,hvw,one_pow]
  have hsign : (actualD5SignProduct81 (R:=Raw K) e)^2=1 :=
    actualD5SignProductSquared81 e hs
  have hC : (g.comp h).comp (MvPolynomial.C : Coeff K →+* Raw K)=MvPolynomial.C := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change g (h (actualD5RawGround81 K a))=actualD5RawGround81 K a
      rw [actualD5RawSignedWireGroundRead81,actualD5RawSignedWireGroundRead81]
    · intro j
      cases j with
      | none =>
        change g (h (MvPolynomial.C (KMOverlap.UniversalSixth.HROriginalWireBase.z K)))=_
        rw [actualD5RawSignedWireZInnerRead81,map_mul,map_pow,actualD5RawSignedWireGroundRead81,
          actualD5RawSignedWireZInnerRead81]
        change w^2*(v^2*MvPolynomial.C (KMOverlap.UniversalSixth.HROriginalWireBase.z K))=_
        rw [←mul_assoc,hpows,one_mul]
        all_goals rfl
      | some j =>
        change g (h (actualD5LiteralWireRoots81 K j))=actualD5LiteralWireRoots81 K j
        rw [actualD5RawSignedWireRootRead81,map_mul,map_mul,
          actualD5RawSignedWireGroundRead81,map_intCast,actualD5RawSignedWireRootRead81]
        simp only [actualD5InverseWireSigns81,Equiv.apply_symm_apply]
        have he' : ((e (f.symm j):ℤ):Raw K)^2=1 := by
          rcases hs (f.symm j) with he|he <;> norm_num [he]
        change w*(e (f.symm j):Raw K)*
          (v*(e (f.symm j):Raw K)*actualD5LiteralWireRoots81 K j)=_
        calc
          _ = (w*v)*((e (f.symm j):Raw K)^2)*actualD5LiteralWireRoots81 K j := by ring
          _ = _ := by rw [hvw,he',one_mul,one_mul]
  change g.comp h=RingHom.id _
  apply MvPolynomial.ringHom_ext
  · intro a
    exact DFunLike.congr_fun hC a
  · intro j
    cases j with
    | false =>
      change g (h (x K))=x K
      rw [actualD5RawSignedWireXRead81 _ _ _ _ _ hi,map_mul,map_pow,actualD5RawSignedWireGroundRead81,
        actualD5RawSignedWireXRead81 _ _ _ _ _ hi]
      change w^4*(v^4*x K)=_
      rw [←mul_assoc,hpows,one_mul]
    | true =>
      change g (h (y K))=y K
      rw [actualD5RawSignedWireYOuterRead81,map_mul,map_mul,map_pow,
        actualD5RawSignedWireGroundRead81,actualD5RawWireChangeSignProductRead81,
        actualD5RawSignedWireYOuterRead81,actualD5InverseWireSignProduct81]
      change (actualD5SignProduct81 (R:=Raw K) e)*w^3*
          (actualD5SignProduct81 (R:=Raw K) e*v^3*y K)=_
      calc
        _ = (actualD5SignProduct81 (R:=Raw K) e)^2*(w^3*v^3)*y K := by ring
        _ = _ := by rw [hsign,hpows,one_mul,one_mul]

theorem actualD5RawWireChangeInverseComp81
    (hs : ∀ i,e i=1 ∨ e i= -1) (hc : c≠0) (hi : ι^2=-1) :
    (actualD5RawSignedWireChange81 K c⁻¹ ι f.symm (actualD5InverseWireSigns81 f e)).comp
      (actualD5RawSignedWireChange81 K c ι f e)=RingHom.id (Raw K) := by
  have h' := actualD5RawWireChangeCompInverse81 K c⁻¹ ι f.symm (actualD5InverseWireSigns81 f e)
    (fun i => hs (f.symm i)) (inv_ne_zero hc) hi
  have he : actualD5InverseWireSigns81 f.symm (actualD5InverseWireSigns81 f e)=e := by
    funext i
    simp [actualD5InverseWireSigns81]
  simpa [he] using h'

/-- Both maps descend through the same literal principal equation,
and the inverse identities descend by its actual quotient recursor. -/
theorem actualD5WireTargetChangeCompInverse81
    (hs : ∀ i,e i=1 ∨ e i= -1) (hc : c≠0) (hi : ι^2=-1) :
    (actualD5SignedWireTargetMap81 K c ι f e hs hc hi).comp
      (actualD5SignedWireTargetMap81 K c⁻¹ ι f.symm (actualD5InverseWireSigns81 f e)
        (fun i => hs (f.symm i)) (inv_ne_zero hc) hi) = RingHom.id (KMOverlap.UniversalSixth.HROriginalWireBase.Surface K) := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro a
  simp only [RingHom.comp_apply,actualD5SignedWireTargetMapOnRaw81]
  exact congrArg (Ideal.Quotient.mk (EquationIdeal K))
    (DFunLike.congr_fun (actualD5RawWireChangeCompInverse81 K c ι f e hs hc hi) a)

theorem actualD5WireTargetChangeInverseComp81
    (hs : ∀ i,e i=1 ∨ e i= -1) (hc : c≠0) (hi : ι^2=-1) :
    (actualD5SignedWireTargetMap81 K c⁻¹ ι f.symm (actualD5InverseWireSigns81 f e)
        (fun i => hs (f.symm i)) (inv_ne_zero hc) hi).comp
      (actualD5SignedWireTargetMap81 K c ι f e hs hc hi)=RingHom.id (KMOverlap.UniversalSixth.HROriginalWireBase.Surface K) := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro a
  simp only [RingHom.comp_apply,actualD5SignedWireTargetMapOnRaw81]
  exact congrArg (Ideal.Quotient.mk (EquationIdeal K))
    (DFunLike.congr_fun (actualD5RawWireChangeInverseComp81 K c ι f e hs hc hi) a)

def actualD5WireTargetSignedNormalizationEquiv81
    (hs : ∀ i,e i=1 ∨ e i= -1) (hc : c≠0) (hi : ι^2=-1) :
    KMOverlap.UniversalSixth.HROriginalWireBase.Surface K ≃+* KMOverlap.UniversalSixth.HROriginalWireBase.Surface K :=
  RingEquiv.ofRingHom
    (actualD5SignedWireTargetMap81 K c ι f e hs hc hi)
    (actualD5SignedWireTargetMap81 K c⁻¹ ι f.symm (actualD5InverseWireSigns81 f e)
      (fun i => hs (f.symm i)) (inv_ne_zero hc) hi)
    (actualD5WireTargetChangeCompInverse81 K c ι f e hs hc hi)
    (actualD5WireTargetChangeInverseComp81 K c ι f e hs hc hi)

#print axioms actualD5RawSignedWireGroundRead81
#print axioms actualD5RawSignedWireRootRead81
#print axioms actualD5RawSignedWireZInnerRead81
#print axioms actualD5RawSignedWireXRead81
#print axioms actualD5RawSignedWireYOuterRead81
#print axioms actualD5RawWireChangeCompInverse81
#print axioms actualD5RawWireChangeInverseComp81
#print axioms actualD5WireTargetChangeCompInverse81
#print axioms actualD5WireTargetChangeInverseComp81
#print axioms actualD5WireTargetSignedNormalizationEquiv81
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMFiveRootPolynomial
end
