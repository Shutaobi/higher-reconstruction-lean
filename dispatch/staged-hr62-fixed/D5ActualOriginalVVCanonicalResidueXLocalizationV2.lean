import D5ActualOriginalVVCanonicalResidueCommon

/-! On the exact VV overlap, further restriction at its literal
common X′ is faithful on the coordinate ring and on a free line.
These are cancellation checks used with the genuinely smooth
relative canonical line, not a theorem identifying that line. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
open W4Universal UniversalResidual UniversalSixth
universe u v
variable (K : Type u) [Field K] [CharZero K]
variable (r : Fin 5) (J : Finset (Fin 4))

theorem originalSwitchedResidueX_pow_mul_inj (n : ℕ) :
    Function.Injective (fun a : SwitchedPivot K r J => originalSwitchedResidueX K r J ^ n * a) := by
  induction n with
  | zero => simpa only [pow_zero, one_mul] using (Function.injective_id :
      Function.Injective (id : SwitchedPivot K r J → SwitchedPivot K r J))
  | succ n ih =>
    intro a b e
    apply ih
    apply originalSwitchedResidueX_mul_inj K r J
    simpa only [pow_succ', mul_assoc] using e

abbrev OriginalSwitchedResidueXOpen :=
  Localization.Away (originalSwitchedResidueX K r J)

def originalSwitchedResidueXOpenRead : SwitchedPivot K r J →+* OriginalSwitchedResidueXOpen K r J :=
  algebraMap _ _

theorem originalSwitchedResidueXOpenRead_inj :
    Function.Injective (originalSwitchedResidueXOpenRead K r J) := by
  intro a b e
  obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq
    (S := OriginalSwitchedResidueXOpen K r J) (originalSwitchedResidueX K r J)
    (show algebraMap (SwitchedPivot K r J) (OriginalSwitchedResidueXOpen K r J) a =
      algebraMap (SwitchedPivot K r J) (OriginalSwitchedResidueXOpen K r J) b from e)
  exact originalSwitchedResidueX_pow_mul_inj K r J n hn

theorem originalSwitchedResidueX_regular_on_freeLine {M : Type v}
    [AddCommGroup M] [Module (SwitchedPivot K r J) M]
    (e : M ≃ₗ[SwitchedPivot K r J] SwitchedPivot K r J) (n : ℕ) :
    Function.Injective (fun c : M => originalSwitchedResidueX K r J ^ n • c) := by
  intro a b h
  apply e.injective
  apply originalSwitchedResidueX_pow_mul_inj K r J n
  have he := congrArg e h
  simpa only [map_smul, smul_eq_mul] using he

#print axioms originalSwitchedResidueX_pow_mul_inj
#print axioms originalSwitchedResidueXOpenRead_inj
#print axioms originalSwitchedResidueX_regular_on_freeLine
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
end
