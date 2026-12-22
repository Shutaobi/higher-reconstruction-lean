import HigherReconstruction.D5GeoDrop

/-! Both ring maps for the native removal of the original t variable.
Chart.Axis.u is the literal receiving coordinate for the old y. The
left inverse and comparison to the already verified original erase
map hold on all formal series, not just polynomials. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
open MvPowerSeries (HasSubst X substAlgHom)
universe u
variable (K : Type u) [Field K]

local instance centralOriginalVFinite : Fintype V :=
  Fintype.ofList [V.t, V.y, V.z, V.x] (by intro j; cases j <;> simp)

def d5centralVars : V → Chart.Ring3 K
  | .t => 0
  | .x => X Chart.Axis.x
  | .y => X Chart.Axis.u
  | .z => X Chart.Axis.z

def d5centralRestoreVars : Chart.Axis → S K
  | .x => X V.x
  | .u => X V.y
  | .z => X V.z

private theorem d5centralVars_hasSubst : HasSubst (d5centralVars K) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro j
  cases j <;> simp [d5centralVars]

private theorem d5centralRestoreVars_hasSubst : HasSubst (d5centralRestoreVars K) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro j
  cases j <;> simp [d5centralRestoreVars]

def d5centralCut : S K →ₐ[K] Chart.Ring3 K :=
  substAlgHom (d5centralVars_hasSubst K)

def d5centralRestore : Chart.Ring3 K →ₐ[K] S K :=
  substAlgHom (d5centralRestoreVars_hasSubst K)

theorem d5centralCut_X (j : V) : d5centralCut K (X j) = d5centralVars K j :=
  MvPowerSeries.substAlgHom_X (d5centralVars_hasSubst K) j

theorem d5centralRestore_X (j : Chart.Axis) :
    d5centralRestore K (X j) = d5centralRestoreVars K j :=
  MvPowerSeries.substAlgHom_X (d5centralRestoreVars_hasSubst K) j

theorem d5centralCut_restore (f : Chart.Ring3 K) :
    d5centralCut K (d5centralRestore K f) = f := by
  apply Chart.composed_id (d5centralRestoreVars_hasSubst K) (d5centralVars_hasSubst K) _ f
  intro j
  cases j
  · exact d5centralCut_X K V.x
  · exact d5centralCut_X K V.y
  · exact d5centralCut_X K V.z

theorem d5centralRestore_cut (f : S K) :
    d5centralRestore K (d5centralCut K f) = Local.drop V.t f := by
  apply Chart.composed (d5centralVars_hasSubst K) (d5centralRestoreVars_hasSubst K)
    (Local.erase_subst V.t) _ f
  intro j
  cases j
  · exact map_zero (d5centralRestore K)
  · exact d5centralRestore_X K Chart.Axis.u
  · exact d5centralRestore_X K Chart.Axis.z
  · exact d5centralRestore_X K Chart.Axis.x

#print axioms d5centralCut_X
#print axioms d5centralRestore_X
#print axioms d5centralCut_restore
#print axioms d5centralRestore_cut
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
