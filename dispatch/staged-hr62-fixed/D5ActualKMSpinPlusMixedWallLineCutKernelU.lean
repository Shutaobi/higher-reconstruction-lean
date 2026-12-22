import D5ActualKMSpinPlusMixedWallLineCutStandardU
import D5ActualKMSpinPlusWallULocalizedAxisKernel

/-! The actual Laurent line cut is onto and has precisely the localized
actual U kernel. Both localization identifications are the native
ones; no flatness of the Cartan wall specialization is presumed. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem actualKMSpinPlusMixedWallLineCut_ker_U :
    RingHom.ker (actualKMSpinPlusMixedWallLineCut K) =
      Ideal.span {actualKMSpinPlusMixedWallFromU K (actualKMSpinPlusWallUAxisGenerator K)} := by
  let A := ActualKMSpinPlusWallUAmbientOpen K
  let L := ActualKMSpinPlusMixedUWallStd K
  let e := actualKMSpinPlusMixedWallUPrincipalEquiv K
  let eB := actualKMSpinPlusMixedULineStdEquiv K
  let s := actualKMSpinPlusMixedULineStdCut K
  let f := actualKMSpinPlusMixedWallLineCut K
  let r := actualKMSpinPlusWallUAxisGenerator K
  let t := actualKMSpinPlusMixedWallFromU K r
  have hL : RingHom.ker s = Ideal.span {algebraMap A L r} :=
    actualWallLocalizedPrincipalKernel (actualKMSpinPlusMixedWallUDenom K) r
      (actualKMSpinPlusWallULocalizedAxis K) s
      (actualKMSpinPlusMixedULineStdCut_reads K) (actualKMSpinPlusWallULocalizedAxis_ker K)
  have hComp : RingHom.ker (f.comp e.toRingHom) = RingHom.ker s := by
    rw [actualKMSpinPlusMixedWallLineCut_standardU]
    ext x
    change (eB (s x) = 0) ↔ s x = 0
    constructor
    · intro h
      exact eB.injective (h.trans eB.toRingHom.map_zero'.symm)
    · intro h
      exact (congrArg eB h).trans eB.toRingHom.map_zero'
  have hElt : e.symm t = algebraMap A L r :=
    e.injective ((e.apply_symm_apply t).trans (actualKMSpinPlusMixedWallUPrincipalEquiv_reads K r).symm)
  have h' : RingHom.ker (f.comp e.toRingHom) = Ideal.span {e.symm t} :=
    hComp.trans (hL.trans (congrArg (fun z : L => Ideal.span ({z} : Set L)) hElt.symm))
  have hh := actualWallPrincipalKernel_conjugate e.symm (f.comp e.toRingHom) t h'
  have hBack : (f.comp e.toRingHom).comp e.symm.toRingHom = f :=
    RingHom.ext (fun x => congrArg f (e.apply_symm_apply x))
  rw [hBack] at hh
  exact hh

theorem actualKMSpinPlusMixedWallLineCut_surjective :
    Function.Surjective (actualKMSpinPlusMixedWallLineCut K) := by
  let e := actualKMSpinPlusMixedWallUPrincipalEquiv K
  let eB := actualKMSpinPlusMixedULineStdEquiv K
  let s := actualKMSpinPlusMixedULineStdCut K
  have hL : Function.Surjective s :=
    actualWallLocalizedMapSurjective (actualKMSpinPlusMixedWallUDenom K)
      (actualKMSpinPlusWallULocalizedAxis K) s (actualKMSpinPlusMixedULineStdCut_reads K)
      (actualKMSpinPlusWallULocalizedAxis_surjective K)
  have h : Function.Surjective ((actualKMSpinPlusMixedWallLineCut K).comp e.toRingHom) :=
    (actualKMSpinPlusMixedWallLineCut_standardU K).symm ▸ eB.surjective.comp hL
  intro y
  obtain ⟨x,hx⟩ := h y
  exact ⟨e x,hx⟩

#print axioms actualKMSpinPlusMixedWallLineCut_ker_U
#print axioms actualKMSpinPlusMixedWallLineCut_surjective
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
