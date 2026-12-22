import D5ActualOriginalWireZeroPolynomialForward
import HROriginalKMClosedWireOriginScalar

/-! The closed point of the independent old Cartan-zero affine
surface is an actual polynomial origin, independent of the arc, the
square root, and completion. Its composite with the original Wire
quotient is exactly the actual completed residue map on original
Wire coordinates. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMClosedWireOrigin
universe u
variable (K : Type u) [Field K]

def originalWireZeroPolyAtOrigin : OriginalWireZeroRaw K →+* K :=
  MvPolynomial.eval₂Hom (MvPolynomial.eval₂Hom (RingHom.id K) (fun _ : Unit => 0)) (fun _ : Bool => 0)

theorem originalWireZeroPolyAtOrigin_kills :
    originalWireZeroPolyAtOrigin K (originalWireZeroEquation K) = 0 := by
  simp [originalWireZeroPolyAtOrigin, originalWireZeroEquation, originalWireZeroZ]

def originalWireZeroPolynomialOrigin : OriginalWireZeroPolynomialRing K →+* K :=
  Ideal.Quotient.lift (originalWireZeroPolynomialIdeal K) (originalWireZeroPolyAtOrigin K) (by
    have hle : originalWireZeroPolynomialIdeal K ≤ RingHom.ker (originalWireZeroPolyAtOrigin K) := by
      apply Ideal.span_le.mpr
      intro a ha
      obtain rfl := Set.mem_singleton_iff.mp ha
      exact RingHom.mem_ker.mpr (originalWireZeroPolyAtOrigin_kills K)
    exact fun _ ha => hle ha)

def originalWireZeroOriginRead : OriginalWireZeroCartanRing K →+* K :=
  (originalWireZeroPolynomialOrigin K).comp (originalWireZeroToPolynomial K)

theorem originalWireZeroOriginRead_raw (a : HROriginalWireBase.Raw K) :
    originalWireZeroOriginRead K (originalWireZeroCartanQuotient K
      (Ideal.Quotient.mk (HROriginalWireBase.EquationIdeal K) a)) =
        originalWireZeroPolyAtOrigin K (originalWireZeroRawRead K a) :=
  congrArg (originalWireZeroPolynomialOrigin K) (originalWireZeroToPolynomial_reads_raw K a)

theorem originalWireZeroOriginRead_constant (a : K) :
    originalWireZeroOriginRead K (originalWireZeroCartanConstant K a) = a := by
  have h := congrArg (originalWireZeroPolynomialOrigin K) (originalWireZeroToPolynomial_reads_constant K a)
  exact h.trans (by simp [originalWireZeroPolynomialOrigin, originalWireZeroPolynomialQuotient, originalWireZeroPolyAtOrigin])

theorem originalWireZeroOriginRead_surjective : Function.Surjective (originalWireZeroOriginRead K) :=
  fun a => ⟨originalWireZeroCartanConstant K a, originalWireZeroOriginRead_constant K a⟩

open GenericDoubleRoot Weyl Singular
variable [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem originalWireZeroOriginRead_same_completed_residue :
    (originalWireZeroOriginRead K).comp (originalWireZeroCartanQuotient K) =
      originalWireClosedScalar K c i hi := by
  let Q : HROriginalWireBase.Raw K →+* HROriginalWireBase.Surface K :=
    Ideal.Quotient.mk (HROriginalWireBase.EquationIdeal K)
  let L := ((originalWireZeroOriginRead K).comp (originalWireZeroCartanQuotient K)).comp Q
  let R := (originalWireClosedScalar K c i hi).comp Q
  have coeff : L.comp MvPolynomial.C = R.comp MvPolynomial.C := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change originalWireZeroOriginRead K (originalWireZeroCartanQuotient K (Q (MvPolynomial.C (MvPolynomial.C a)))) =
        originalWireClosedScalar K c i hi (originalWireGround K a)
      rw [originalWireClosedScalar_ground]
      exact (originalWireZeroOriginRead_raw K _).trans (by
        simp [originalWireZeroRawRead, originalWireZeroCoeffRead, originalWireZeroPolyAtOrigin])
    · intro a
      change originalWireZeroOriginRead K (originalWireZeroCartanQuotient K (Q (MvPolynomial.C (MvPolynomial.X a)))) =
        originalWireClosedScalar K c i hi (originalWireOriginMark K (.inr a))
      rw [originalWireClosedScalar_mark]
      refine (originalWireZeroOriginRead_raw K _).trans ?_
      cases a with
      | none => simp [originalWireZeroRawRead, originalWireZeroCoeffRead, originalWireZeroPolyAtOrigin]
      | some j => simp [originalWireZeroRawRead, originalWireZeroCoeffRead, originalWireZeroPolyAtOrigin]
  have raw : L = R := by
    apply MvPolynomial.ringHom_ext
    · intro a
      exact DFunLike.congr_fun coeff a
    · intro j
      change originalWireZeroOriginRead K (originalWireZeroCartanQuotient K (Q (MvPolynomial.X j))) =
        originalWireClosedScalar K c i hi (originalWireOriginMark K (.inl j))
      rw [originalWireClosedScalar_mark]
      exact (originalWireZeroOriginRead_raw K _).trans (by simp [originalWireZeroRawRead, originalWireZeroPolyAtOrigin])
  exact Ideal.Quotient.ringHom_ext raw

#print axioms originalWireZeroPolyAtOrigin_kills
#print axioms originalWireZeroOriginRead_raw
#print axioms originalWireZeroOriginRead_constant
#print axioms originalWireZeroOriginRead_surjective
#print axioms originalWireZeroOriginRead_same_completed_residue
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
