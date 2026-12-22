import D5ActualKMSpinPlusMixedV2LineStdCut
import D5ActualKMSpinPlusMixedWallLineQuotient
import D5ActualKMSpinPlusWallV2PlaneAxisKernel

/-! The actual V-line map reaches the same Laurent ring by genuine
localization at the old native V₂ denominator after its actual axis
cut. Use the already constructed same mixed line quotient, not a
separate polynomial-line model. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open UniversalResidual
universe u
variable (K : Type u) [Field K] [CharZero K]

def actualKMSpinPlusMixedV2LineAwayEquiv :
    ActualKMSpinPlusMixedV2LineStd K ≃+* ActualKMSpinPlusWallUMixed K := by
  let A := ActualKMSpinPlusWallVPlane K
  let L := ActualKMSpinPlusMixedV2WallStd K
  let Q := ActualKMSpinPlusMixedWallAmbient K
  let e := actualKMSpinPlusMixedWallV2PrincipalEquiv K
  let f := actualKMSpinPlusMixedWallLineCut K
  let s := actualKMSpinPlusMixedV2LineStdCut K
  let m := actualKMSpinPlusMixedV2LineAwayToMixed K
  let r₀ : A := (MvPolynomial.X true : A) - (1 : A)
  let r : L := algebraMap A L r₀
  let q : Q := actualKMSpinPlusMixedWallRead K (actualKMSpinPlusWallMixedV2OriginalRing K (qAt K 2))-1
  have hE : e r = q :=
    (actualKMSpinPlusMixedWallV2PrincipalEquiv_reads K r₀).trans (actualKMSpinPlusMixedWallFromV2_reads_generator K)
  have hQ : RingHom.ker f = Ideal.span {e r} :=
    (actualKMSpinPlusMixedWallLineCut_ker K).trans
      (congrArg (fun z : Q => Ideal.span ({z} : Set Q)) hE.symm)
  have hL : RingHom.ker (f.comp e.toRingHom) = Ideal.span {r} :=
    actualWallPrincipalKernel_conjugate e f r hQ
  have hS : RingHom.ker s = Ideal.span {r} :=
    actualWallLocalizedPrincipalKernel (actualKMSpinPlusMixedWallV2Denom K) r₀
      (actualKMSpinPlusWallV2PlaneAxis K) s (actualKMSpinPlusMixedV2LineStdCut_reads K)
      (actualKMSpinPlusWallV2PlaneAxis_ker K)
  have hK : RingHom.ker (m.comp s) = RingHom.ker s :=
    (congrArg (fun l : L →+* ActualKMSpinPlusWallUMixed K => RingHom.ker l)
      (actualKMSpinPlusMixedWallLineCut_standardV2 K)).trans (hL.trans hS.symm)
  have hs : Function.Surjective s :=
    actualWallLocalizedMapSurjective (actualKMSpinPlusMixedWallV2Denom K)
      (actualKMSpinPlusWallV2PlaneAxis K) s (actualKMSpinPlusMixedV2LineStdCut_reads K)
      (actualKMSpinPlusWallV2PlaneAxis_surjective K)
  refine RingEquiv.ofBijective m ⟨?_,?_⟩
  · intro x y h
    obtain ⟨a,rfl⟩ := hs x
    obtain ⟨b,rfl⟩ := hs y
    have hh : (m.comp s) a = (m.comp s) b := h
    have hz : a-b ∈ RingHom.ker (m.comp s) :=
      RingHom.mem_ker.mpr ((map_sub (m.comp s) a b).trans (sub_eq_zero.mpr hh))
    exact sub_eq_zero.mp ((map_sub s a b).symm.trans (RingHom.mem_ker.mp (hK ▸ hz)))
  · intro y
    obtain ⟨a,ha⟩ := ((actualKMSpinPlusMixedWallLineCut_surjective K).comp e.surjective) y
    exact ⟨s a,(RingHom.congr_fun (actualKMSpinPlusMixedWallLineCut_standardV2 K) a).trans ha⟩

theorem actualKMSpinPlusMixedV2LineAwayEquiv_reads (a : Polynomial (ActualKMSpinPlusWallBase K)) :
    actualKMSpinPlusMixedV2LineAwayEquiv K (algebraMap _ _ a) =
      actualKMSpinPlusWallVLineToMixed K a :=
  actualKMSpinPlusMixedV2LineAwayToMixed_reads K a

#print axioms actualKMSpinPlusMixedV2LineAwayEquiv
#print axioms actualKMSpinPlusMixedV2LineAwayEquiv_reads
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
