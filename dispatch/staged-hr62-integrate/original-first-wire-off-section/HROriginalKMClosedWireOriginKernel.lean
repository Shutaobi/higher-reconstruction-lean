import HROriginalKMClosedWireOriginScalar

/-! The kernel of the actual original wire closed-residue map is
the ideal of its eight original marked generators. Prove this on the
given two polynomial levels and the genuine original wire quotient. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedWireOrigin
open GenericDoubleRoot Weyl Singular
universe u
variable (K : Type u) [Field K]

def originalWireOriginIdeal : Ideal (HROriginalWireBase.Surface K) :=
  Ideal.span (Set.range (originalWireOriginMark K))

private theorem originalWireOriginMk_mark (a : Sum Bool (Option (Fin 5))) :
    Ideal.Quotient.mk (originalWireOriginIdeal K) (originalWireOriginMark K a) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self a))

variable [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem originalWireOrigin_mk_reads (x : HROriginalWireBase.Surface K) :
    Ideal.Quotient.mk (originalWireOriginIdeal K) x =
      Ideal.Quotient.mk (originalWireOriginIdeal K) (originalWireGround K (originalWireClosedScalar K c i hi x)) := by
  let J := originalWireOriginIdeal K
  let S := HROriginalWireBase.Surface K
  let Q := S ⧸ J
  let j : S →+* Q := Ideal.Quotient.mk J
  let f : S →+* S := (originalWireGround K).comp (originalWireClosedScalar K c i hi)
  let pre : HROriginalWireBase.Raw K →+* S := Ideal.Quotient.mk (HROriginalWireBase.EquationIdeal K)
  let L : HROriginalWireBase.Raw K →+* Q := j.comp pre
  let R : HROriginalWireBase.Raw K →+* Q := (j.comp f).comp pre
  have hC : L.comp MvPolynomial.C = R.comp MvPolynomial.C := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change j (originalWireGround K a) =
        j (originalWireGround K (originalWireClosedScalar K c i hi (originalWireGround K a)))
      rw [originalWireClosedScalar_ground]
    · intro a
      change j (originalWireOriginMark K (.inr a)) =
        j (originalWireGround K (originalWireClosedScalar K c i hi (originalWireOriginMark K (.inr a))))
      rw [originalWireClosedScalar_mark, map_zero, map_zero]
      exact originalWireOriginMk_mark K (.inr a)
  have hRaw : L = R := by
    apply MvPolynomial.ringHom_ext
    · intro a
      exact DFunLike.congr_fun hC a
    · intro a
      change j (originalWireOriginMark K (.inl a)) =
        j (originalWireGround K (originalWireClosedScalar K c i hi (originalWireOriginMark K (.inl a))))
      rw [originalWireClosedScalar_mark, map_zero, map_zero]
      exact originalWireOriginMk_mark K (.inl a)
  have h : j = j.comp f := Ideal.Quotient.ringHom_ext hRaw
  exact DFunLike.congr_fun h x

theorem originalWireClosedScalar_ker :
    RingHom.ker (originalWireClosedScalar K c i hi) = originalWireOriginIdeal K := by
  apply le_antisymm
  · intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [originalWireOrigin_mk_reads K c i hi x, RingHom.mem_ker.mp hx, map_zero, map_zero]
  · apply Ideal.span_le.mpr
    rintro _ ⟨a, rfl⟩
    exact RingHom.mem_ker.mpr (originalWireClosedScalar_mark K c i hi a)

theorem originalWireClosedScalar_surjective :
    Function.Surjective (originalWireClosedScalar K c i hi) :=
  fun a => ⟨originalWireGround K a, originalWireClosedScalar_ground K c i hi a⟩

#print axioms originalWireOrigin_mk_reads
#print axioms originalWireClosedScalar_ker
#print axioms originalWireClosedScalar_surjective
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedWireOrigin
