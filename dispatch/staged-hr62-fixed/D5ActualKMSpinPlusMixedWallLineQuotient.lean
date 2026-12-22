import D5ActualKMSpinPlusMixedWallLineCutKernelU
import D5ActualKMSpinPlusMixedWallUGenerator

/-! The genuine Laurent component is the quotient of the actual
pre-curve mixed wall by the single shared parameter q₂-1. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open UniversalResidual
universe u
variable (K : Type u) [Field K] [CharZero K]

def actualKMSpinPlusMixedWallLineIdeal : Ideal (ActualKMSpinPlusMixedWallAmbient K) :=
  Ideal.span {(actualKMSpinPlusMixedWallRead K)
    (actualKMSpinPlusWallMixedV2OriginalRing K (qAt K 2))-1}

theorem actualKMSpinPlusMixedWallLineCut_ker :
    RingHom.ker (actualKMSpinPlusMixedWallLineCut K) = actualKMSpinPlusMixedWallLineIdeal K := by
  let f := actualKMSpinPlusMixedWallRead K
  let z := f (exactOldVDenseU_Z K)
  let v := f (exactOldVDenseU_U K)
  let b := f (actualKMSpinPlusAmbientRoot K 3)
  let q := f (actualKMSpinPlusWallMixedV2OriginalRing K (qAt K 2))
  obtain ⟨_,_,hu,hz,_⟩ := actualKMSpinPlusMixedAmbient_conormal K f (actualKMSpinPlusMixedWallRead_eq_zero K)
  rw [actualKMSpinPlusMixedWallLineCut_ker_U,actualKMSpinPlusMixedWallFromU_reads_generator]
  change Ideal.span {z+b^2} = Ideal.span {q-1}
  rw [hz,mul_comm (q-1) (v^2-b^2)]
  exact Ideal.span_singleton_mul_left_unit hu (q-1)

private def actualKMSpinPlusMixedWallLineFromQuotient :
    (ActualKMSpinPlusMixedWallAmbient K ⧸ actualKMSpinPlusMixedWallLineIdeal K) →+* ActualKMSpinPlusWallUMixed K :=
  Ideal.Quotient.lift _ (actualKMSpinPlusMixedWallLineCut K) (fun _ ha =>
    RingHom.mem_ker.mp ((actualKMSpinPlusMixedWallLineCut_ker K).symm ▸ ha))

def actualKMSpinPlusMixedWallLineQuotientEquiv :
    (ActualKMSpinPlusMixedWallAmbient K ⧸ actualKMSpinPlusMixedWallLineIdeal K) ≃+* ActualKMSpinPlusWallUMixed K := by
  let f := actualKMSpinPlusMixedWallLineCut K
  refine RingEquiv.ofBijective (actualKMSpinPlusMixedWallLineFromQuotient K) ⟨?_,?_⟩
  · intro x y h
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
    have h₀ : f a = f b := h
    have ha : a-b ∈ RingHom.ker f :=
      RingHom.mem_ker.mpr ((map_sub f a b).trans (sub_eq_zero.mpr h₀))
    have hb : a-b ∈ actualKMSpinPlusMixedWallLineIdeal K :=
      actualKMSpinPlusMixedWallLineCut_ker K ▸ ha
    let m := Ideal.Quotient.mk (actualKMSpinPlusMixedWallLineIdeal K)
    have h₁ : m (a-b) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hb
    exact sub_eq_zero.mp ((map_sub m a b).symm.trans h₁)
  · intro y
    obtain ⟨a,h⟩ := actualKMSpinPlusMixedWallLineCut_surjective K y
    exact ⟨Ideal.Quotient.mk _ a,h⟩

theorem actualKMSpinPlusMixedWallLineQuotientEquiv_reads (a : ActualKMSpinPlusMixedWallAmbient K) :
    actualKMSpinPlusMixedWallLineQuotientEquiv K (Ideal.Quotient.mk _ a) =
      actualKMSpinPlusMixedWallLineCut K a := rfl

#print axioms actualKMSpinPlusMixedWallLineCut_ker
#print axioms actualKMSpinPlusMixedWallLineQuotientEquiv
#print axioms actualKMSpinPlusMixedWallLineQuotientEquiv_reads
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
