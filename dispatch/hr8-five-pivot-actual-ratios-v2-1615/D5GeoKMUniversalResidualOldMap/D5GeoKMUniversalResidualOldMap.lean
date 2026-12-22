import D5GeoKMUniversalResidualOldDense

/-! The actual map from the original (unlocalized) old v-chart into every
universal pivot. The separate extension inverts the same P_v on both
rings, not on a whole pivot of the completed threefold. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
universe u
open W4Universal
variable (K : Type u) [Field K]

local instance residualMapPivotRing (r : Fin 5) : CommRing (EAt K r) :=
  Ideal.Quotient.commRing (pivotAtIdeal K r)
local instance residualMapPivotModule (r : Fin 5) : Module (EAt K r) (EAt K r) :=
  @Semiring.toModule (EAt K r) (Ideal.Quotient.semiring (pivotAtIdeal K r))
local instance residualMapPivotAct (r : Fin 5) : DistribMulAction (EAt K r) (EAt K r) :=
  (residualMapPivotModule K r).toDistribMulAction
local instance residualMapOldRing : CommRing (OldVChart K) :=
  Ideal.Quotient.commRing (oldVChartIdeal K)
local instance residualMapOldModule : Module (OldVChart K) (OldVChart K) :=
  @Semiring.toModule (OldVChart K) (Ideal.Quotient.semiring (oldVChartIdeal K))
local instance residualMapOldAct : DistribMulAction (OldVChart K) (OldVChart K) :=
  (residualMapOldModule K).toDistribMulAction

def residualOpen (r : Fin 5) : EAt K r →+* EAtDense K r := algebraMap _ _

private def residualOldVar (r : Fin 5) : Bool → EAt K r
  | false => oldXAt K r
  | true => oldYAt K r
private def residualOldRaw (r : Fin 5) : OldVPoly K →+* EAt K r :=
  MvPolynomial.eval₂Hom (eAtCoeff K r) (residualOldVar K r)
private theorem residualOldRaw_C (r : Fin 5) (a : Cartan K) :
    residualOldRaw K r (MvPolynomial.C a) = eAtCoeff K r a := by
  simp only [residualOldRaw, MvPolynomial.eval₂Hom_C]
private theorem residualOldRaw_X (r : Fin 5) (j : Bool) :
    residualOldRaw K r (MvPolynomial.X j) = residualOldVar K r j := by
  simp only [residualOldRaw, MvPolynomial.eval₂Hom_X']
private theorem residualOldRaw_kills (r : Fin 5) :
    oldVChartIdeal K ≤ RingHom.ker (residualOldRaw K r) := by
  apply Ideal.span_le.mpr
  intro z hz
  have h : z = MvPolynomial.X false * MvPolynomial.X true + MvPolynomial.C (2 * vProduct K) :=
    Set.mem_singleton_iff.mp hz
  subst z
  apply RingHom.mem_ker.mpr
  simpa only [(residualOldRaw K r).map_add, (residualOldRaw K r).map_mul,
    residualOldRaw_C, residualOldRaw_X, residualOldVar, map_mul, map_ofNat]
    using pivot_old_ambient_relation K r

def oldToResidual (r : Fin 5) : OldVChart K →+* EAt K r :=
  Ideal.Quotient.lift (oldVChartIdeal K) (residualOldRaw K r)
    (fun _ h => RingHom.mem_ker.mp (residualOldRaw_kills K r h))
theorem oldToResidual_C (r : Fin 5) (a : Cartan K) :
    oldToResidual K r (oldVCoeff K a) = eAtCoeff K r a := by
  simpa only [oldToResidual, oldVCoeff, RingHom.comp_apply, oldVMk, Ideal.Quotient.lift_mk]
    using residualOldRaw_C K r a
theorem oldToResidual_X (r : Fin 5) : oldToResidual K r (oldVX K) = oldXAt K r := by
  simpa only [oldToResidual, oldVX, oldVMk, Ideal.Quotient.lift_mk, residualOldVar]
    using residualOldRaw_X K r false
theorem oldToResidual_Y (r : Fin 5) : oldToResidual K r (oldVY K) = oldYAt K r := by
  simpa only [oldToResidual, oldVY, oldVMk, Ideal.Quotient.lift_mk, residualOldVar]
    using residualOldRaw_X K r true

private def oldToResidualOpen (r : Fin 5) : OldVChart K →+* EAtDense K r :=
  (residualOpen K r).comp (oldToResidual K r)
private theorem oldToResidual_den_unit (r : Fin 5) :
    IsUnit (oldToResidualOpen K r (oldVProduct K)) := by
  change IsUnit (residualOpen K r (oldToResidual K r (oldVCoeff K (vProduct K))))
  rw [oldToResidual_C]
  exact IsLocalization.Away.algebraMap_isUnit (S := EAtDense K r) (eAtCoeff K r (vProduct K))

def oldDenseToResidualDense (r : Fin 5) : OldVDense K →+* EAtDense K r :=
  IsLocalization.Away.lift (S := OldVDense K) (g := oldToResidualOpen K r)
    (oldVProduct K) (oldToResidual_den_unit K r)
private theorem oldDenseToResidual_read (r : Fin 5) (a : OldVChart K) :
    oldDenseToResidualDense K r (oldVOpen K a) = residualOpen K r (oldToResidual K r a) :=
  IsLocalization.Away.lift_eq (S := OldVDense K) (g := oldToResidualOpen K r)
    (oldVProduct K) (oldToResidual_den_unit K r) a
theorem oldDenseToResidual_C (r : Fin 5) (a : Cartan K) :
    oldDenseToResidualDense K r (gCoeff K a) = residualOpen K r (eAtCoeff K r a) :=
  (oldDenseToResidual_read K r (oldVCoeff K a)).trans
    (congrArg (residualOpen K r) (oldToResidual_C K r a))
theorem oldDenseToResidual_X (r : Fin 5) :
    oldDenseToResidualDense K r (gX K) = residualOpen K r (oldXAt K r) :=
  (oldDenseToResidual_read K r (oldVX K)).trans
    (congrArg (residualOpen K r) (oldToResidual_X K r))
theorem oldDenseToResidual_Y (r : Fin 5) :
    oldDenseToResidualDense K r (gY K) = residualOpen K r (oldYAt K r) :=
  (oldDenseToResidual_read K r (oldVY K)).trans
    (congrArg (residualOpen K r) (oldToResidual_Y K r))

#print axioms oldToResidual
#print axioms oldToResidual_C
#print axioms oldToResidual_X
#print axioms oldToResidual_Y
#print axioms oldDenseToResidualDense
#print axioms oldDenseToResidual_C
#print axioms oldDenseToResidual_X
#print axioms oldDenseToResidual_Y

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
