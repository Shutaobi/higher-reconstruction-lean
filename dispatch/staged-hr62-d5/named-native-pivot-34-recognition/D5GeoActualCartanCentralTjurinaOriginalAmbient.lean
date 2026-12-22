import HROriginalKMActualD5CentralDuValRing
import D5GeoActualCartanCentralTjurinaFormalBox

/-! The exact formal central chart uses (x,u,z), with u the
literal image of original y. Reindex both ways into (0,1,2) and
check the original D5 equation, not just the set of its zeros. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
open HigherReconstruction.D5Contact.Formal.Geometry.Weyl
open HigherReconstruction.D5Contact.Formal.Geometry.Weyl.CentralTjurina
  (Formal polynomialInclusion actualD5Central_polynomial)
open MvPowerSeries (HasSubst substAlgHom)
universe u
variable (K : Type u) [Field K]

def oldTjurinaAxis : Chart.Axis → Fin 3
  | .x => 0
  | .u => 1
  | .z => 2

def newTjurinaAxis : Fin 3 → Chart.Axis := ![Chart.Axis.x, Chart.Axis.u, Chart.Axis.z]

def oldTjurinaVars (j : Chart.Axis) : Formal K := MvPowerSeries.X (oldTjurinaAxis j)

def newTjurinaVars (j : Fin 3) : Chart.Ring3 K := MvPowerSeries.X (newTjurinaAxis j)

private theorem oldTjurinaVars_hasSubst : HasSubst (oldTjurinaVars K) := by
  exact MvPowerSeries.hasSubst_of_constantCoeff_zero (fun j => by simp [oldTjurinaVars])

private theorem newTjurinaVars_hasSubst : HasSubst (newTjurinaVars K) := by
  exact MvPowerSeries.hasSubst_of_constantCoeff_zero (fun j => by simp [newTjurinaVars])

def oldTjurinaAmbientRead : Chart.Ring3 K →ₐ[K] Formal K := substAlgHom (oldTjurinaVars_hasSubst K)

def oldTjurinaAmbientBack : Formal K →ₐ[K] Chart.Ring3 K := substAlgHom (newTjurinaVars_hasSubst K)

theorem oldTjurinaAmbientRead_X (j : Chart.Axis) :
    oldTjurinaAmbientRead K (MvPowerSeries.X j) = oldTjurinaVars K j :=
  MvPowerSeries.substAlgHom_X (oldTjurinaVars_hasSubst K) j

theorem oldTjurinaAmbientBack_X (j : Fin 3) :
    oldTjurinaAmbientBack K (MvPowerSeries.X j) = newTjurinaVars K j :=
  MvPowerSeries.substAlgHom_X (newTjurinaVars_hasSubst K) j

private theorem oldTjurinaAmbient_back_read (f : Chart.Ring3 K) :
    oldTjurinaAmbientBack K (oldTjurinaAmbientRead K f) = f := by
  apply Chart.composed_id (oldTjurinaVars_hasSubst K) (newTjurinaVars_hasSubst K) _ f
  intro j
  cases j
  · exact oldTjurinaAmbientBack_X K 0
  · exact oldTjurinaAmbientBack_X K 1
  · exact oldTjurinaAmbientBack_X K 2

private theorem oldTjurinaAmbient_read_back (f : Formal K) :
    oldTjurinaAmbientRead K (oldTjurinaAmbientBack K f) = f := by
  apply Chart.composed_id (newTjurinaVars_hasSubst K) (oldTjurinaVars_hasSubst K) _ f
  intro j
  fin_cases j
  · exact oldTjurinaAmbientRead_X K Chart.Axis.x
  · exact oldTjurinaAmbientRead_X K Chart.Axis.u
  · exact oldTjurinaAmbientRead_X K Chart.Axis.z

def oldTjurinaAmbientEquiv : Chart.Ring3 K ≃ₐ[K] Formal K where
  toFun := oldTjurinaAmbientRead K
  invFun := oldTjurinaAmbientBack K
  left_inv := oldTjurinaAmbient_back_read K
  right_inv := oldTjurinaAmbient_read_back K
  map_add' := map_add (oldTjurinaAmbientRead K)
  map_mul' := map_mul (oldTjurinaAmbientRead K)
  commutes' := (oldTjurinaAmbientRead K).commutes

theorem oldTjurinaAmbientEquiv_X (j : Chart.Axis) :
    oldTjurinaAmbientEquiv K (MvPowerSeries.X j) = oldTjurinaVars K j :=
  oldTjurinaAmbientRead_X K j

theorem oldTjurinaAmbientEquiv_reads_DuValEquation :
    oldTjurinaAmbientEquiv K (originalD5DuValEquation K) =
      polynomialInclusion K (ActualCartanFibrePolynomial (0 : Vec K)) := by
  rw [actualD5Central_polynomial]
  simp [originalD5DuValEquation, oldTjurinaAmbientEquiv_X, oldTjurinaVars,
    oldTjurinaAxis, polynomialInclusion]

#print axioms oldTjurinaAmbientEquiv
#print axioms oldTjurinaAmbientEquiv_X
#print axioms oldTjurinaAmbientEquiv_reads_DuValEquation
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
