import D5ActualOriginalOldPuBaseDilationV2
import D5GeoKMUniversalSixthActualElimination

/-! Dilation on the literal old sixth-chart ring. Localize the same
polynomial map, then conjugate by the checked old U elimination. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable (K : Type u) [Field K]

private theorem originalOldPuDilation_map_powers (s : Kˣ) :
    (Submonoid.powers (oldUPu K * oldUH K)).map
      (originalOldPuBaseUnitDilation K s).toRingHom.toMonoidHom =
      Submonoid.powers (oldUPu K * oldUH K) := by
  rw [Submonoid.map_powers]
  exact congrArg (fun a : OldUBase K => Submonoid.powers a)
    (originalOldPuBaseDilation_PuH K s)

def originalOldPuHDilation (s : Kˣ) : OldUBasePuH K ≃+* OldUBasePuH K :=
  IsLocalization.ringEquivOfRingEquiv
    (M := Submonoid.powers (oldUPu K * oldUH K))
    (T := Submonoid.powers (oldUPu K * oldUH K))
    (OldUBasePuH K) (OldUBasePuH K) (originalOldPuBaseUnitDilation K s)
    (originalOldPuDilation_map_powers K s)

theorem originalOldPuHDilation_read (s : Kˣ) (a : OldUBase K) :
    originalOldPuHDilation K s (oldUBasePuHRead K a) =
      oldUBasePuHRead K (originalOldPuBaseDilation K s a) :=
  IsLocalization.ringEquivOfRingEquiv_eq
    (M := Submonoid.powers (oldUPu K * oldUH K))
    (T := Submonoid.powers (oldUPu K * oldUH K))
    (S := OldUBasePuH K) (Q := OldUBasePuH K)
    (j := originalOldPuBaseUnitDilation K s) (originalOldPuDilation_map_powers K s) a

variable [CharZero K]

def originalOldPuNativeDilation (s : Kˣ) : OldUPrincipal K ≃+* OldUPrincipal K :=
  (oldUPuEliminationEquiv K).trans
    ((originalOldPuHDilation K s).trans (oldUPuEliminationEquiv K).symm)

theorem originalOldPuNativeDilation_read (s : Kˣ) (a : OldUBase K) :
    originalOldPuNativeDilation K s (oldUBaseToPu K a) =
      oldUBaseToPu K (originalOldPuBaseDilation K s a) := by
  apply (oldUPuEliminationEquiv K).injective
  simp only [originalOldPuNativeDilation, RingEquiv.trans_apply, RingEquiv.apply_symm_apply,
    oldUPuElimination_read, originalOldPuHDilation_read]

#print axioms originalOldPuHDilation_read
#print axioms originalOldPuNativeDilation
#print axioms originalOldPuNativeDilation_read
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
