import HROriginalKMOriginalCartanBase

/-! On the literal old Wire equation, set X=P and Y=S. The
two determinantal terms vanish. Keep all five original roots,
and for the retraction set the remaining coefficient Z to zero.
This proves faithfulness of B on the old Wire before any arc. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalWireBase HROriginalKMOriginalCartanBase
universe u v
variable (K : Type u) [Field K]

private def originalWireCoeffRootRetract : Coeff K →+* OriginalParameters K :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun
    | none => 0
    | some j => MvPolynomial.X j)

private theorem originalWireCoeffRootRetract_rename :
    (originalWireCoeffRootRetract K).comp (MvPolynomial.rename (some : Fin 5 → Option (Fin 5))).toRingHom =
      RingHom.id (OriginalParameters K) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change (originalWireCoeffRootRetract K) (MvPolynomial.rename (some : Fin 5 → Option (Fin 5))
      (MvPolynomial.C a)) = _
    rw [MvPolynomial.rename_C]
    exact MvPolynomial.eval₂Hom_C _ _ _
  · intro j
    change (originalWireCoeffRootRetract K) (MvPolynomial.rename (some : Fin 5 → Option (Fin 5))
      (MvPolynomial.X j)) = _
    rw [MvPolynomial.rename_X]
    exact MvPolynomial.eval₂Hom_X' _ _ _

private def originalWireCartanRawRetract : Raw K →+* OriginalParameters K :=
  MvPolynomial.eval₂Hom (originalWireCoeffRootRetract K) (fun
    | false => originalWireCoeffRootRetract K (p K)
    | true => originalWireCoeffRootRetract K (s K))

private theorem originalWireCartanRawRetract_C (a : Coeff K) :
    originalWireCartanRawRetract K (MvPolynomial.C a) = originalWireCoeffRootRetract K a :=
  MvPolynomial.eval₂Hom_C _ _ _

private theorem originalWireCartanRawRetract_X :
    originalWireCartanRawRetract K (x K) = originalWireCoeffRootRetract K (p K) :=
  MvPolynomial.eval₂Hom_X' _ _ _

private theorem originalWireCartanRawRetract_Y :
    originalWireCartanRawRetract K (y K) = originalWireCoeffRootRetract K (s K) :=
  MvPolynomial.eval₂Hom_X' _ _ _

private theorem originalWireCartanRawRetract_kills :
    originalWireCartanRawRetract K (equation K) = 0 := by
  simp only [equation, map_add, map_sub, map_mul, originalWireCartanRawRetract_C,
    originalWireCartanRawRetract_X, originalWireCartanRawRetract_Y, sub_self, zero_mul, zero_add]

def originalWireCartanRetract : Surface K →+* OriginalParameters K :=
  Ideal.Quotient.lift (EquationIdeal K) (originalWireCartanRawRetract K) (by
    have h : EquationIdeal K ≤ RingHom.ker (originalWireCartanRawRetract K) := by
      apply Ideal.span_le.mpr
      intro a ha
      rw [Set.mem_singleton_iff.mp ha]
      exact RingHom.mem_ker.mpr (originalWireCartanRawRetract_kills K)
    exact fun _ ha => RingHom.mem_ker.mp (h ha))

theorem originalWireCartanRetract_read (a : OriginalParameters K) :
    originalWireCartanRetract K (originalBToSurface K a) = a := by
  simp only [originalBToSurface, originalBToSurfaceRaw, RingHom.comp_apply,
    originalWireCartanRetract, Ideal.Quotient.lift_mk, originalWireCartanRawRetract_C]
  exact DFunLike.congr_fun (originalWireCoeffRootRetract_rename K) a

theorem originalBToSurface_inj : Function.Injective (originalBToSurface K) := by
  intro x y h
  exact (originalWireCartanRetract_read K x).symm.trans
    ((congrArg (originalWireCartanRetract K) h).trans (originalWireCartanRetract_read K y))

theorem originalWireCartanFaithfulRead_injective {F : Type v} [CommRing F]
    (f : Surface K →+* F) (hf : Function.Injective f) :
    Function.Injective (f.comp (originalBToSurface K)) :=
  hf.comp (originalBToSurface_inj K)

#print axioms originalWireCartanRetract_read
#print axioms originalWireCartanFaithfulRead_injective
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
