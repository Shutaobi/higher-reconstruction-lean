import HROriginalKMD5GeneralSurfaceShear
import HROriginalKMD5CentralThreeAmbientEquiv
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The original transverse substitution has exactly the kernel
(t-a x-b y-d z). This kernel is an actual consequence of the
invertible original shear and the recorded three-variable projection,
not an assumption about the subring or the sliced hypersurface. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGeneralSurface
open HROriginalKMTargetCentralEquation
open MvPowerSeries (X C HasSubst substAlgHom)
universe u
variable {K : Type u} [Field K]

local instance generalSurfaceCutVFinite : Fintype V :=
  Fintype.ofList [V.t,V.y,V.z,V.x] (by intro j; cases j <;> simp)

theorem originalD5SurfaceCut_agrees_shift (a b d : K) (f : S K) :
    Surface.cut a b d f = d5centralCut K (originalD5TShiftEquiv a b d f) := by
  symm
  have hcut : HasSubst (d5centralVars K) := by
    apply MvPowerSeries.hasSubst_of_constantCoeff_zero
    intro j
    cases j <;> simp [d5centralVars]
  change substAlgHom hcut
      (substAlgHom (originalD5TShift_hasSubst a b d) f) = Surface.cut a b d f
  apply Chart.composed (originalD5TShift_hasSubst a b d) hcut (Surface.hyper_subst a b d) _ f
  intro j
  change d5centralCut K (originalD5TShiftVars a b d j) = Surface.hyper a b d j
  cases j
  · change d5centralCut K (X V.t + originalD5PlaneSlope a b d) =
      C a * X Chart.Axis.x + C b * X Chart.Axis.u + C d * X Chart.Axis.z
    have hc (r : K) : d5centralCut K (C r) = C r := (d5centralCut K).commutes r
    simp only [originalD5PlaneSlope, map_add, map_mul, hc, d5centralCut_X, d5centralVars, zero_add]
  · exact d5centralCut_X K V.y
  · exact d5centralCut_X K V.z
  · exact d5centralCut_X K V.x

def originalD5GeneralHyperplaneIdeal (a b d : K) : Ideal (S K) :=
  Ideal.span {X V.t - originalD5PlaneSlope a b d}

theorem originalD5GeneralHyperplaneIdeal_eq_kernel (a b d : K) :
    originalD5GeneralHyperplaneIdeal a b d = RingHom.ker (Surface.cut a b d) := by
  let e := originalD5TShiftEquiv a b d
  have hs : RingHom.ker (Surface.cut a b d) =
      Ideal.comap e.toRingEquiv (RingHom.ker (d5centralCut K)) := by
    ext f
    change Surface.cut a b d f = 0 ↔ d5centralCut K (e f) = 0
    rw [originalD5SurfaceCut_agrees_shift]
  rw [hs, ← d5centralTimeIdeal_eq_kernel K]
  change Ideal.span {X V.t - originalD5PlaneSlope a b d} =
    Ideal.comap e.toRingEquiv (Ideal.span {X V.t})
  rw [← Ideal.map_symm e.toRingEquiv, Ideal.map_span, Set.image_singleton]
  change _ = Ideal.span {(originalD5TShiftEquiv a b d).symm (X V.t)}
  rw [originalD5TShiftEquiv_symm_t]

theorem originalD5SurfaceCut_surjective (a b d : K) : Function.Surjective (Surface.cut a b d) := by
  intro g
  refine ⟨(originalD5TShiftEquiv a b d).symm (d5centralRestore K g), ?_⟩
  rw [originalD5SurfaceCut_agrees_shift, AlgEquiv.apply_symm_apply]
  exact d5centralCut_restore K g

def originalD5GeneralHyperplaneAmbientEquiv (a b d : K) :
    (S K ⧸ originalD5GeneralHyperplaneIdeal a b d) ≃ₐ[K] Chart.Ring3 K :=
  (Ideal.quotientEquivAlgOfEq K (originalD5GeneralHyperplaneIdeal_eq_kernel a b d)).trans
    (Ideal.quotientKerAlgEquivOfSurjective (originalD5SurfaceCut_surjective a b d))

theorem originalD5GeneralHyperplaneAmbientEquiv_read (a b d : K) (f : S K) :
    originalD5GeneralHyperplaneAmbientEquiv a b d
        (Ideal.Quotient.mk (originalD5GeneralHyperplaneIdeal a b d) f) =
      Surface.cut a b d f := by
  unfold originalD5GeneralHyperplaneAmbientEquiv
  rw [AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk]
  exact Ideal.kerLiftAlg_mk (Surface.cut a b d) f

#print axioms originalD5SurfaceCut_agrees_shift
#print axioms originalD5GeneralHyperplaneIdeal_eq_kernel
#print axioms originalD5SurfaceCut_surjective
#print axioms originalD5GeneralHyperplaneAmbientEquiv_read
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGeneralSurface
