import D5ActualKMSpinPlusMixedWallAndOriginAmbient
import D5ActualKMSpinPlusWallMixedOldVCartan

/-! The actual mixed open of the line is reached from the literal
pre-curve mixed wall by descending the previously checked original
mixed map, not by choosing a fresh parametrization. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal
universe u
variable (K : Type u) [Field K] [CharZero K]

private theorem actualKMSpinPlusMixedOldLine_root (j : Fin 5) :
    actualKMSpinPlusWallMixedOldVRead K (actualKMSpinPlusAmbientRoot K j) =
      actualKMSpinPlusWallVLineToMixed K (Polynomial.C (actualKMSpinPlusWallRead K (MvPolynomial.X j))) :=
  (actualKMSpinPlusWallMixedOldVRead_cartan K (MvPolynomial.X (some j))).trans
    (congrArg (actualKMSpinPlusWallVLineToMixed K) (actualKMSpinPlusWallCoeff_X K (some j)))

theorem actualKMSpinPlusMixedOldLine_kills_wall :
    actualKMSpinPlusWallMixedOldVRead K (actualKMSpinPlusMixedWallEquation K) = 0 := by
  let g : ActualKMSpinPlusWallBase K →+* ActualKMSpinPlusWallUMixed K :=
    (actualKMSpinPlusWallVLineToMixed K).comp Polynomial.C
  have h : actualKMSpinPlusWallRead K (actualKMSpinPlusWallEquation K) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  calc
    _ = g (actualKMSpinPlusWallRead K (MvPolynomial.X (3 : Fin 5))) +
        g (actualKMSpinPlusWallRead K (MvPolynomial.X (4 : Fin 5))) := by
      rw [actualKMSpinPlusMixedWallEquation,map_add,actualKMSpinPlusMixedOldLine_root,
        actualKMSpinPlusMixedOldLine_root]
      rfl
    _ = g (actualKMSpinPlusWallRead K (actualKMSpinPlusWallEquation K)) := by
      rw [actualKMSpinPlusWallEquation,map_add (actualKMSpinPlusWallRead K),map_add g]
    _ = 0 := (congrArg g h).trans (map_zero g)

def actualKMSpinPlusMixedWallLineCut :
    ActualKMSpinPlusMixedWallAmbient K →+* ActualKMSpinPlusWallUMixed K := by
  let f := actualKMSpinPlusWallMixedOldVRead K
  have h : actualKMSpinPlusMixedWallIdeal K ≤ RingHom.ker f := by
    apply Ideal.span_le.mpr
    intro a ha
    exact RingHom.mem_ker.mpr ((congrArg f (Set.mem_singleton_iff.mp ha)).trans
      (actualKMSpinPlusMixedOldLine_kills_wall K))
  exact Ideal.Quotient.lift _ f (fun a ha => RingHom.mem_ker.mp (h ha))

theorem actualKMSpinPlusMixedWallLineCut_reads_old (a : OldVDenseU K) :
    actualKMSpinPlusMixedWallLineCut K (actualKMSpinPlusMixedWallRead K a) =
      actualKMSpinPlusWallMixedOldVRead K a := rfl

#print axioms actualKMSpinPlusMixedOldLine_kills_wall
#print axioms actualKMSpinPlusMixedWallLineCut_reads_old
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
