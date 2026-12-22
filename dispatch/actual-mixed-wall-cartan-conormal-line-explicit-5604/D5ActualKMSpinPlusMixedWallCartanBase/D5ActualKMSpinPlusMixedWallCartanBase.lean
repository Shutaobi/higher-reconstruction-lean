import D5ActualKMSpinPlusMixedWallAndOriginAmbient
import D5ActualKMSpinPlusWallCartanOrigin

/-! The same original Cartan polynomial ring maps to the mixed
ambient via its five old roots, not via the additional old v coordinate.
The exact chosen plus wall descends on this original overlap. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal HROriginalKMOriginalCartanBase
universe u
variable (K : Type u) [Field K]

def actualKMSpinPlusMixedAmbientCartan : OriginalParameters K →+* OldVDenseU K :=
  (exactOldVDenseUCartan K).comp (MvPolynomial.rename (some : Fin 5 → Option (Fin 5))).toRingHom

theorem actualKMSpinPlusMixedAmbientCartan_X (j : Fin 5) :
    actualKMSpinPlusMixedAmbientCartan K (MvPolynomial.X j) = actualKMSpinPlusAmbientRoot K j := by
  change exactOldVDenseUCartan K
    (MvPolynomial.rename (some : Fin 5 → Option (Fin 5)) (MvPolynomial.X j)) =
      exactOldVDenseUCartan K (MvPolynomial.X (some j))
  rw [MvPolynomial.rename_X]

theorem actualKMSpinPlusMixedAmbientCartan_wall :
    actualKMSpinPlusMixedAmbientCartan K (actualKMSpinPlusWallEquation K) =
      actualKMSpinPlusMixedWallEquation K := by
  unfold actualKMSpinPlusWallEquation actualKMSpinPlusMixedWallEquation
  rw [map_add,actualKMSpinPlusMixedAmbientCartan_X,actualKMSpinPlusMixedAmbientCartan_X]

def actualKMSpinPlusMixedWallFromBase :
    ActualKMSpinPlusWallBase K →+* ActualKMSpinPlusMixedWallAmbient K := by
  let f := (actualKMSpinPlusMixedWallRead K).comp (actualKMSpinPlusMixedAmbientCartan K)
  have hEq : f (actualKMSpinPlusWallEquation K) = 0 := by
    let q : OldVDenseU K →+* ActualKMSpinPlusMixedWallAmbient K := actualKMSpinPlusMixedWallRead K
    calc
      _ = q (actualKMSpinPlusMixedWallEquation K) :=
        congrArg q (actualKMSpinPlusMixedAmbientCartan_wall K)
      _ = q (actualKMSpinPlusAmbientRoot K 3) + q (actualKMSpinPlusAmbientRoot K 4) :=
        q.toAddMonoidHom.map_add' (actualKMSpinPlusAmbientRoot K 3) (actualKMSpinPlusAmbientRoot K 4)
      _ = 0 := actualKMSpinPlusMixedWallRead_eq_zero K
  have h : actualKMSpinPlusWallIdeal K ≤ RingHom.ker f := by
    apply Ideal.span_le.mpr
    intro b hb
    exact RingHom.mem_ker.mpr ((congrArg f (Set.mem_singleton_iff.mp hb)).trans hEq)
  exact Ideal.Quotient.lift _ f (fun a ha => RingHom.mem_ker.mp (h ha))

theorem actualKMSpinPlusMixedWallFromBase_read (a : OriginalParameters K) :
    actualKMSpinPlusMixedWallFromBase K (actualKMSpinPlusWallRead K a) =
      actualKMSpinPlusMixedWallRead K (actualKMSpinPlusMixedAmbientCartan K a) := rfl

#print axioms actualKMSpinPlusMixedAmbientCartan_X
#print axioms actualKMSpinPlusMixedAmbientCartan_wall
#print axioms actualKMSpinPlusMixedWallFromBase_read
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
