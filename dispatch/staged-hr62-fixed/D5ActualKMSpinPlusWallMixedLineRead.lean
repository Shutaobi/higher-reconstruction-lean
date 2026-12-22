import D5ActualKMSpinPlusWallOriginalUSixthOpen

/-! The overlap in the source relative spin-plus line is the
literal D(u·P_u H) of the U affine. It carries the true old sixth
read and the reciprocal-coordinate V polynomial read. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open Polynomial
universe u
variable (K : Type u) [Field K]

def actualKMSpinPlusWallUMixedDenom : Polynomial (ActualKMSpinPlusWallBase K) :=
  X * actualKMSpinPlusWallUSixthDenom K

abbrev ActualKMSpinPlusWallUMixed := Localization.Away (actualKMSpinPlusWallUMixedDenom K)

def actualKMSpinPlusWallUMixedBase :
    Polynomial (ActualKMSpinPlusWallBase K) →+* ActualKMSpinPlusWallUMixed K :=
  algebraMap _ _

theorem actualKMSpinPlusWallUMixed_PuH_isUnit :
    IsUnit (actualKMSpinPlusWallUMixedBase K (actualKMSpinPlusWallUSixthDenom K)) :=
  IsLocalization.Away.isUnit_of_dvd (S := ActualKMSpinPlusWallUMixed K)
    (actualKMSpinPlusWallUMixedDenom K) ⟨X, mul_comm _ _⟩

theorem actualKMSpinPlusWallUMixed_u_isUnit :
    IsUnit (actualKMSpinPlusWallUMixedBase K X) :=
  IsLocalization.Away.isUnit_of_dvd (S := ActualKMSpinPlusWallUMixed K)
    (actualKMSpinPlusWallUMixedDenom K) ⟨actualKMSpinPlusWallUSixthDenom K, rfl⟩

def actualKMSpinPlusWallUOpenToMixed : ActualKMSpinPlusWallUSixthOpen K →+* ActualKMSpinPlusWallUMixed K :=
  IsLocalization.Away.lift (S := ActualKMSpinPlusWallUSixthOpen K) (g := actualKMSpinPlusWallUMixedBase K)
    (actualKMSpinPlusWallUSixthDenom K) (actualKMSpinPlusWallUMixed_PuH_isUnit K)

theorem actualKMSpinPlusWallUOpenToMixed_read (a : Polynomial (ActualKMSpinPlusWallBase K)) :
    actualKMSpinPlusWallUOpenToMixed K (algebraMap _ (ActualKMSpinPlusWallUSixthOpen K) a) =
      actualKMSpinPlusWallUMixedBase K a :=
  IsLocalization.Away.lift_eq (S := ActualKMSpinPlusWallUSixthOpen K) (g := actualKMSpinPlusWallUMixedBase K)
    (actualKMSpinPlusWallUSixthDenom K) (actualKMSpinPlusWallUMixed_PuH_isUnit K) a

def actualKMSpinPlusWallUMixedInvU : ActualKMSpinPlusWallUMixed K :=
  ↑((actualKMSpinPlusWallUMixed_u_isUnit K).unit⁻¹)

theorem actualKMSpinPlusWallUMixed_u_mul_inv :
    actualKMSpinPlusWallUMixedBase K (Polynomial.X : Polynomial (ActualKMSpinPlusWallBase K)) *
      actualKMSpinPlusWallUMixedInvU K = 1 := by
  let h := actualKMSpinPlusWallUMixed_u_isUnit K
  change (actualKMSpinPlusWallUMixedBase K Polynomial.X) * ↑(h.unit⁻¹) = 1
  calc
    _ = (↑(h.unit * h.unit⁻¹) : ActualKMSpinPlusWallUMixed K) := by rw [Units.val_mul, h.unit_spec]
    _ = 1 := by simp

def actualKMSpinPlusWallVLineToMixed :
    Polynomial (ActualKMSpinPlusWallBase K) →+* ActualKMSpinPlusWallUMixed K :=
  Polynomial.eval₂RingHom ((actualKMSpinPlusWallUMixedBase K).comp Polynomial.C) (actualKMSpinPlusWallUMixedInvU K)

theorem actualKMSpinPlusWallVLineToMixed_C (a : ActualKMSpinPlusWallBase K) :
    actualKMSpinPlusWallVLineToMixed K (C a) = actualKMSpinPlusWallUMixedBase K (C a) :=
  Polynomial.eval₂_C _ _

theorem actualKMSpinPlusWallVLineToMixed_X :
    actualKMSpinPlusWallVLineToMixed K X = actualKMSpinPlusWallUMixedInvU K :=
  Polynomial.eval₂_X _ _

variable [CharZero K]

def actualKMSpinPlusWallOriginalUSixthToMixed : OldUPrincipal K →+* ActualKMSpinPlusWallUMixed K :=
  (actualKMSpinPlusWallUOpenToMixed K).comp (actualKMSpinPlusWallOriginalUSixthRead K)

theorem actualKMSpinPlusWallOriginalUSixthToMixed_base (a : OldUBase K) :
    actualKMSpinPlusWallOriginalUSixthToMixed K (oldUBaseToPu K a) =
      actualKMSpinPlusWallUMixedBase K (actualKMSpinPlusWallUSixthBaseRead K a) :=
  (congrArg (fun z : ActualKMSpinPlusWallUSixthOpen K => actualKMSpinPlusWallUOpenToMixed K z)
    (actualKMSpinPlusWallOriginalUSixthRead_base K a)).trans (actualKMSpinPlusWallUOpenToMixed_read K _)

#print axioms actualKMSpinPlusWallUOpenToMixed_read
#print axioms actualKMSpinPlusWallUMixed_u_mul_inv
#print axioms actualKMSpinPlusWallVLineToMixed_C
#print axioms actualKMSpinPlusWallVLineToMixed_X
#print axioms actualKMSpinPlusWallOriginalUSixthToMixed_base
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
