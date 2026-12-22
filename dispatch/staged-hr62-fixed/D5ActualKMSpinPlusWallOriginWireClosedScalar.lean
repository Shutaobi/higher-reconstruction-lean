import D5ActualKMSpinPlusWallOriginWireMarks

/-! The actual fifth wall contraction at the Cartan origin is the
same Wire scalar as the completed closed residue. This does not
identify the whole time-zero surface with the closed fibre. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalWireBase HROriginalKMClosedWireOrigin
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i^2 = -1)

theorem actualKMSpinPlusWallOriginWirePoint_closedScalar :
    actualKMSpinPlusWallOriginWirePointRead K = originalWireClosedScalar K c i hi := by
  let l := actualKMSpinPlusWallOriginWirePointRead K
  let r := originalWireClosedScalar K c i hi
  let p : HROriginalWireBase.Raw K →+* HROriginalWireBase.Surface K :=
    Ideal.Quotient.mk (HROriginalWireBase.EquationIdeal K)
  have hC : (l.comp p).comp MvPolynomial.C = (r.comp p).comp MvPolynomial.C := by
    apply MvPolynomial.ringHom_ext
    · intro x
      change l (originalWireGround K x) = r (originalWireGround K x)
      rw [actualKMSpinPlusWallOriginWirePoint_ground, originalWireClosedScalar_ground]
    · intro j
      change l (originalWireOriginMark K (.inr j)) = r (originalWireOriginMark K (.inr j))
      rw [actualKMSpinPlusWallOriginWirePoint_mark, originalWireClosedScalar_mark]
  apply Ideal.Quotient.ringHom_ext
  change l.comp p = r.comp p
  apply MvPolynomial.ringHom_ext
  · intro x
    exact RingHom.congr_fun hC x
  · intro j
    change l (originalWireOriginMark K (.inl j)) = r (originalWireOriginMark K (.inl j))
    rw [actualKMSpinPlusWallOriginWirePoint_mark, originalWireClosedScalar_mark]

#print axioms actualKMSpinPlusWallOriginWirePoint_closedScalar
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
