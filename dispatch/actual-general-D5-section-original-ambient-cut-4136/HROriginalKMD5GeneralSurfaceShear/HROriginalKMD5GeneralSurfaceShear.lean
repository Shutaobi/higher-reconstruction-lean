import HigherReconstruction.D5GeoHyperplane

/-! Native formal shear for a linear section with nonzero t-coefficient.
Its inverse sends original t to t minus the three-variable slope.
Both inverse identities are on entire original formal series. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGeneralSurface
open MvPowerSeries (X C HasSubst substAlgHom)
universe u
variable {K : Type u} [Field K]

local instance generalSurfaceVFinite : Fintype V :=
  Fintype.ofList [V.t,V.y,V.z,V.x] (by intro j; cases j <;> simp)

def originalD5PlaneSlope (a b d : K) : S K :=
  C a * X V.x + C b * X V.y + C d * X V.z

def originalD5TShiftVars (a b d : K) : V → S K
  | .t => X V.t + originalD5PlaneSlope a b d
  | j => X j

theorem originalD5TShift_hasSubst (a b d : K) : HasSubst (originalD5TShiftVars a b d) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro j
  cases j <;> simp [originalD5TShiftVars, originalD5PlaneSlope]

def originalD5TShift (a b d : K) : S K →ₐ[K] S K :=
  substAlgHom (originalD5TShift_hasSubst a b d)

theorem originalD5TShift_X (a b d : K) (j : V) :
    originalD5TShift a b d (X j) = originalD5TShiftVars a b d j :=
  MvPowerSeries.substAlgHom_X (originalD5TShift_hasSubst a b d) j

private theorem originalD5PlaneSlope_neg (a b d : K) :
    originalD5PlaneSlope (-a) (-b) (-d) = -originalD5PlaneSlope a b d := by
  simp only [originalD5PlaneSlope, map_neg]
  ring

private theorem originalD5TShift_fixes_slope (p q r a b d : K) :
    originalD5TShift p q r (originalD5PlaneSlope a b d) = originalD5PlaneSlope a b d := by
  have hc (j : K) : originalD5TShift p q r (C j) = C j := (originalD5TShift p q r).commutes j
  simp only [originalD5PlaneSlope, map_add, map_mul, hc, originalD5TShift_X,
    originalD5TShiftVars]

theorem originalD5TShift_cancel (a b d : K) (f : S K) :
    originalD5TShift (-a) (-b) (-d) (originalD5TShift a b d f) = f := by
  apply Chart.composed_id (originalD5TShift_hasSubst a b d)
    (originalD5TShift_hasSubst (-a) (-b) (-d)) _ f
  intro j
  cases j
  · change originalD5TShift (-a) (-b) (-d) (X V.t + originalD5PlaneSlope a b d) = X V.t
    rw [map_add, originalD5TShift_X, originalD5TShift_fixes_slope]
    change X V.t + originalD5PlaneSlope (-a) (-b) (-d) + originalD5PlaneSlope a b d = X V.t
    rw [originalD5PlaneSlope_neg]
    ring
  · exact originalD5TShift_X (-a) (-b) (-d) V.y
  · exact originalD5TShift_X (-a) (-b) (-d) V.z
  · exact originalD5TShift_X (-a) (-b) (-d) V.x

def originalD5TShiftEquiv (a b d : K) : S K ≃ₐ[K] S K :=
  AlgEquiv.ofAlgHom (originalD5TShift a b d) (originalD5TShift (-a) (-b) (-d))
    (AlgHom.ext fun f => by
      simpa only [AlgHom.comp_apply, AlgHom.id_apply, neg_neg] using
        originalD5TShift_cancel (-a) (-b) (-d) f)
    (AlgHom.ext fun f => originalD5TShift_cancel a b d f)

theorem originalD5TShiftEquiv_symm_t (a b d : K) :
    (originalD5TShiftEquiv a b d).symm (X V.t) = X V.t - originalD5PlaneSlope a b d := by
  change originalD5TShift (-a) (-b) (-d) (X V.t) = _
  rw [originalD5TShift_X]
  change X V.t + originalD5PlaneSlope (-a) (-b) (-d) = _
  rw [originalD5PlaneSlope_neg, sub_eq_add_neg]

#print axioms originalD5TShift_cancel
#print axioms originalD5TShiftEquiv
#print axioms originalD5TShiftEquiv_symm_t
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGeneralSurface
