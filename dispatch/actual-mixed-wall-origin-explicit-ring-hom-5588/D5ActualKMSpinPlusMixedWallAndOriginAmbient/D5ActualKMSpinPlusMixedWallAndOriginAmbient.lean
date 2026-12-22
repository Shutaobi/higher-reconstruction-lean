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
  let f : OldVDenseU K →+* ActualKMSpinPlusMixedWallAmbient K := actualKMSpinPlusMixedWallRead K
  calc
    _ = f (actualKMSpinPlusMixedWallEquation K) :=
      (f.toAddMonoidHom.map_add' (actualKMSpinPlusAmbientRoot K 3) (actualKMSpinPlusAmbientRoot K 4)).symm
    _ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

theorem actualKMSpinPlusMixedOriginRead_root (j : Fin 5) :
    actualKMSpinPlusMixedOriginRead K (actualKMSpinPlusAmbientRoot K j) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j,rfl⟩)

def actualKMSpinPlusMixedWallToOrigin :
    ActualKMSpinPlusMixedWallAmbient K →+* ActualKMSpinPlusMixedOriginAmbient K := by
  let f := actualKMSpinPlusMixedOriginRead K
  have h : actualKMSpinPlusMixedWallIdeal K ≤ RingHom.ker f := by
    apply Ideal.span_le.mpr
    intro x hx
    have hx' : x = actualKMSpinPlusMixedWallEquation K := Set.mem_singleton_iff.mp hx
    have hz : f (actualKMSpinPlusMixedWallEquation K) = 0 := by
      calc
        _ = f (actualKMSpinPlusAmbientRoot K 3) + f (actualKMSpinPlusAmbientRoot K 4) :=
          f.toAddMonoidHom.map_add' (actualKMSpinPlusAmbientRoot K 3) (actualKMSpinPlusAmbientRoot K 4)
        _ = 0 + 0 := congrArg₂ (fun x y : ActualKMSpinPlusMixedOriginAmbient K => x+y)
          (actualKMSpinPlusMixedOriginRead_root K 3) (actualKMSpinPlusMixedOriginRead_root K 4)
        _ = 0 := zero_add 0
    exact RingHom.mem_ker.mpr ((congrArg f hx').trans hz)
  exact Ideal.Quotient.lift _ f (fun a ha => RingHom.mem_ker.mp (h ha))

theorem actualKMSpinPlusMixedWallToOrigin_read (a : OldVDenseU K) :
    actualKMSpinPlusMixedWallToOrigin K (actualKMSpinPlusMixedWallRead K a) =
      actualKMSpinPlusMixedOriginRead K a := rfl

#print axioms actualKMSpinPlusMixedWallRead_eq_zero
#print axioms actualKMSpinPlusMixedOriginRead_root
#print axioms actualKMSpinPlusMixedWallToOrigin_read
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
