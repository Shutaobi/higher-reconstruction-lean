import HigherReconstruction.PaperJoins.Sec081ActualLiteralKMWireSignedScalarNormalization

/-! Apply the signed scaling law to the actual raw polynomial ring before
the wire quotient: the identity read is computed from its actual eight
generators. The new signed-coordinate map really preserves the literal
principal equation, and therefore descends to the literal wire target.
No coordinate change between different-chamber resolutions is claimed. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMFiveRootPolynomial
open KMOverlap.UniversalSixth.HROriginalWireBase
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 6000
universe u
variable (K : Type u) [Field K]

def actualD5RawGround81 : K →+* Raw K :=
  (MvPolynomial.C : Coeff K →+* Raw K).comp
    (MvPolynomial.C : K →+* Coeff K)

def actualD5LiteralWireRoots81 (j : Fin 5) : Raw K :=
  MvPolynomial.C (root K j)

def actualD5LiteralWireX81 (ι : K) : Raw K :=
  -(actualD5RawGround81 K ι)*x K

def actualD5LiteralWireY81 : Raw K :=
  -(MvPolynomial.C (KMOverlap.UniversalSixth.HROriginalWireBase.z K))

def actualD5LiteralWireZ81 : Raw K := -(y K)

def actualD5LiteralWireIdentityRead81 (ι : K) : Raw K →+* Raw K :=
  letI : Algebra K (Raw K) := (actualD5RawGround81 K).toAlgebra
  actualD5LiteralWireRead81 K (actualD5LiteralWireRoots81 K)
    (actualD5LiteralWireX81 K ι) (actualD5LiteralWireY81 K) (actualD5LiteralWireZ81 K)
    (actualD5RawGround81 K ι)

/-- The symbolic Y of the raw *polynomial* wire is nonzero.
There is no restriction on its value in any specialized fibre. -/
theorem actualD5LiteralWireYNonzero81 : actualD5LiteralWireY81 K ≠ 0 := by
  unfold actualD5LiteralWireY81 KMOverlap.UniversalSixth.HROriginalWireBase.z
  simp [MvPolynomial.X_ne_zero]

theorem actualD5RawGroundNonzero81 (c : K) (hc : c≠0) :
    actualD5RawGround81 K c≠0 := by
  simpa [actualD5RawGround81] using hc

theorem actualD5RawGroundISquared81 (ι : K) (hi : ι^2=-1) :
    (actualD5RawGround81 K ι)^2=-1 := by
  rw [← map_pow,hi,map_neg,map_one]

private theorem actualD5LiteralWireIdentityCoeff_eq81 :
    letI : Algebra K (Raw K) := (actualD5RawGround81 K).toAlgebra
    actualD5LiteralWireCoeffRead81 K (actualD5LiteralWireRoots81 K) (actualD5LiteralWireY81 K)=
      (MvPolynomial.C : Coeff K →+* Raw K) := by
  letI : Algebra K (Raw K) := (actualD5RawGround81 K).toAlgebra
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [actualD5LiteralWireCoeffRead81,MvPolynomial.eval₂Hom_C]
    all_goals rfl
  · intro j
    rw [actualD5LiteralWireCoeffRead81,MvPolynomial.eval₂Hom_X']
    cases j with
    | none =>
      simp [actualD5LiteralWireY81,KMOverlap.UniversalSixth.HROriginalWireBase.z]
    | some j => rfl

/-- On the literal raw ring the already established sign change from the
canonical H_b expression to the printed AC+BD wire is exactly the
identity when read at these symbolic coordinates. -/
theorem actualD5LiteralWireIdentityRead_eq81 (ι : K) (hi : ι^2=-1) :
    actualD5LiteralWireIdentityRead81 K ι=RingHom.id (Raw K) := by
  letI : Algebra K (Raw K) := (actualD5RawGround81 K).toAlgebra
  have hC := actualD5LiteralWireIdentityCoeff_eq81 K
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [actualD5LiteralWireIdentityRead81,actualD5LiteralWireRead81,MvPolynomial.eval₂Hom_C]
    exact DFunLike.congr_fun hC a
  · intro j
    rw [actualD5LiteralWireIdentityRead81,actualD5LiteralWireRead81,MvPolynomial.eval₂Hom_X']
    cases j with
    | false =>
      change actualD5RawGround81 K ι*actualD5LiteralWireX81 K ι=x K
      unfold actualD5LiteralWireX81
      calc
        _ = -(actualD5RawGround81 K ι)^2*x K := by ring
        _ = _ := by rw [actualD5RawGroundISquared81 K ι hi]; ring
    | true =>
      simp [actualD5LiteralWireZ81,y]

/-- This is an actual raw ring homomorphism in the printed coordinates,
not a new family equation. The inverse signed permutation and reciprocal
scalar are the corresponding opposite coordinate normalization. -/
def actualD5RawSignedWireChange81 (c ι : K) (f : Equiv.Perm (Fin 5))
    (e : Fin 5 → ℤ) : Raw K →+* Raw K :=
  letI : Algebra K (Raw K) := (actualD5RawGround81 K).toAlgebra
  let r := actualD5RawGround81 K c
  actualD5LiteralWireRead81 K (actualD5SignedScaleRoots81 (actualD5LiteralWireRoots81 K) r f e)
    (r^4*actualD5LiteralWireX81 K ι) (r^2*actualD5LiteralWireY81 K)
    (actualD5SignProduct81 (R:=Raw K) e*r^3*actualD5LiteralWireZ81 K)
    (actualD5RawGround81 K ι)

theorem actualD5RawSignedWireChangePrincipalEquation81
    (c ι : K) (f : Equiv.Perm (Fin 5)) (e : Fin 5 → ℤ)
    (hs : ∀ i,e i=1 ∨ e i= -1) (hc : c≠0) (hi : ι^2=-1) :
    actualD5RawSignedWireChange81 K c ι f e (KMOverlap.UniversalSixth.HROriginalWireBase.equation K)=
      (actualD5RawGround81 K c)^8*KMOverlap.UniversalSixth.HROriginalWireBase.equation K := by
  letI : Algebra K (Raw K) := (actualD5RawGround81 K).toAlgebra
  have h := actualD5LiteralWireEquationSignedMarking81 (R:=Raw K) K
    (actualD5LiteralWireRoots81 K) (actualD5RawGround81 K c) f e hs
    (actualD5RawGroundNonzero81 K c hc) (actualD5LiteralWireX81 K ι)
    (actualD5LiteralWireY81 K) (actualD5LiteralWireZ81 K)
    (actualD5RawGround81 K ι) (actualD5RawGroundISquared81 K ι hi)
    (actualD5LiteralWireYNonzero81 K)
  change actualD5RawSignedWireChange81 K c ι f e (KMOverlap.UniversalSixth.HROriginalWireBase.equation K)=
    (actualD5RawGround81 K c)^8*(actualD5LiteralWireIdentityRead81 K ι (KMOverlap.UniversalSixth.HROriginalWireBase.equation K)) at h
  rw [actualD5LiteralWireIdentityRead_eq81 K ι hi,RingHom.id_apply] at h
  exact h

/-- Descend through the same literal wire ideal, before selecting any
tilting-generator comparison. This does not assert an isomorphism of
two differently marked simultaneous-resolution sources. -/
def actualD5SignedWireTargetMap81 (c ι : K) (f : Equiv.Perm (Fin 5))
    (e : Fin 5 → ℤ) (hs : ∀ i,e i=1 ∨ e i= -1) (hc : c≠0) (hi : ι^2=-1) :
    KMOverlap.UniversalSixth.HROriginalWireBase.Surface K →+* KMOverlap.UniversalSixth.HROriginalWireBase.Surface K :=
  Ideal.Quotient.lift (KMOverlap.UniversalSixth.HROriginalWireBase.EquationIdeal K)
    ((Ideal.Quotient.mk (KMOverlap.UniversalSixth.HROriginalWireBase.EquationIdeal K)).comp (actualD5RawSignedWireChange81 K c ι f e))
    (by
      have hI : KMOverlap.UniversalSixth.HROriginalWireBase.EquationIdeal K ≤
          RingHom.ker ((Ideal.Quotient.mk (KMOverlap.UniversalSixth.HROriginalWireBase.EquationIdeal K)).comp
            (actualD5RawSignedWireChange81 K c ι f e)) := by
        apply Ideal.span_le.mpr
        intro a ha
        rw [Set.mem_singleton_iff.mp ha]
        apply RingHom.mem_ker.mpr
        rw [RingHom.comp_apply,actualD5RawSignedWireChangePrincipalEquation81 K c ι f e hs hc hi,map_mul]
        have hzero : Ideal.Quotient.mk (KMOverlap.UniversalSixth.HROriginalWireBase.EquationIdeal K) (KMOverlap.UniversalSixth.HROriginalWireBase.equation K)=0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
        rw [hzero,mul_zero]
      exact fun _ ha => RingHom.mem_ker.mp (hI ha))

theorem actualD5SignedWireTargetMapOnRaw81
    (c ι : K) (f : Equiv.Perm (Fin 5)) (e : Fin 5 → ℤ)
    (hs : ∀ i,e i=1 ∨ e i= -1) (hc : c≠0) (hi : ι^2=-1) (a : Raw K) :
    actualD5SignedWireTargetMap81 K c ι f e hs hc hi (Ideal.Quotient.mk (KMOverlap.UniversalSixth.HROriginalWireBase.EquationIdeal K) a)=
      Ideal.Quotient.mk (KMOverlap.UniversalSixth.HROriginalWireBase.EquationIdeal K) (actualD5RawSignedWireChange81 K c ι f e a) := by
  simp only [actualD5SignedWireTargetMap81,Ideal.Quotient.lift_mk,RingHom.comp_apply]

#print axioms actualD5LiteralWireYNonzero81
#print axioms actualD5RawGroundNonzero81
#print axioms actualD5RawGroundISquared81
#print axioms actualD5LiteralWireIdentityRead_eq81
#print axioms actualD5RawSignedWireChangePrincipalEquation81
#print axioms actualD5SignedWireTargetMapOnRaw81
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMFiveRootPolynomial
end
