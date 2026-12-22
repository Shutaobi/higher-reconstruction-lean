import D5ActualKMSpinPlusMixedAmbientConormal

/-! Literal coefficient cuts of the original mixed ambient ring.
Neither cut imposes the curve equation q₂=1. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable (K : Type u) [Field K]

def actualKMSpinPlusMixedWallEquation : OldVDenseU K :=
  actualKMSpinPlusAmbientRoot K 3 + actualKMSpinPlusAmbientRoot K 4

def actualKMSpinPlusMixedWallIdeal : Ideal (OldVDenseU K) :=
  Ideal.span {actualKMSpinPlusMixedWallEquation K}

def actualKMSpinPlusMixedOriginIdeal : Ideal (OldVDenseU K) :=
  Ideal.span (Set.range (actualKMSpinPlusAmbientRoot K))

abbrev ActualKMSpinPlusMixedWallAmbient :=
  OldVDenseU K ⧸ actualKMSpinPlusMixedWallIdeal K

abbrev ActualKMSpinPlusMixedOriginAmbient :=
  OldVDenseU K ⧸ actualKMSpinPlusMixedOriginIdeal K

def actualKMSpinPlusMixedWallRead : OldVDenseU K →+* ActualKMSpinPlusMixedWallAmbient K :=
  Ideal.Quotient.mk _

def actualKMSpinPlusMixedOriginRead : OldVDenseU K →+* ActualKMSpinPlusMixedOriginAmbient K :=
  Ideal.Quotient.mk _

theorem actualKMSpinPlusMixedWallRead_eq_zero :
    actualKMSpinPlusMixedWallRead K (actualKMSpinPlusAmbientRoot K 3) +
      actualKMSpinPlusMixedWallRead K (actualKMSpinPlusAmbientRoot K 4) = 0 := by
  rw [← map_add]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

theorem actualKMSpinPlusMixedOriginRead_root (j : Fin 5) :
    actualKMSpinPlusMixedOriginRead K (actualKMSpinPlusAmbientRoot K j) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j,rfl⟩)

def actualKMSpinPlusMixedWallToOrigin :
    ActualKMSpinPlusMixedWallAmbient K →+* ActualKMSpinPlusMixedOriginAmbient K :=
  Ideal.Quotient.lift _ (actualKMSpinPlusMixedOriginRead K) (by
    apply Ideal.span_le.mpr
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact show actualKMSpinPlusMixedOriginRead K (actualKMSpinPlusMixedWallEquation K) = 0 from by
      rw [actualKMSpinPlusMixedWallEquation, map_add,
        actualKMSpinPlusMixedOriginRead_root, actualKMSpinPlusMixedOriginRead_root, add_zero])

theorem actualKMSpinPlusMixedWallToOrigin_read (a : OldVDenseU K) :
    actualKMSpinPlusMixedWallToOrigin K (actualKMSpinPlusMixedWallRead K a) =
      actualKMSpinPlusMixedOriginRead K a := rfl

#print axioms actualKMSpinPlusMixedWallRead_eq_zero
#print axioms actualKMSpinPlusMixedOriginRead_root
#print axioms actualKMSpinPlusMixedWallToOrigin_read
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
