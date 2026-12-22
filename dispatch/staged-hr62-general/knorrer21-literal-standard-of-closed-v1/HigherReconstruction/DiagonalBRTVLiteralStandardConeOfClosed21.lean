import HigherReconstruction.DiagonalBRTVLiteralClosedMatrixRead21
import HigherReconstruction.DiagonalBRTVLiteralConeTestRepresents31

/-! The standard signed Factor and representing Test of any original
closed f, with the first Test arrow *equal to f*, not merely another
representative of its cohomology class. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] (φ : k →+* A) {f : A}
private abbrev literalStandardTestTable21 (φ : k →+* A) (f : A) := (literal φ f).dg
local notation "L₀" => literalStandardTestTable21 φ f
variable {Q T : Label f}

def literalStandardConeOfClosed21 (x : (L₀).ZMap Q T 0) : Label f :=
  ULift.up (Factor.literalConeFactor31 Q.down T.down
    (literalClosedMatrix21 φ x) (literalClosedMatrix_mem21 φ x) (literalClosedMatrix_comm21 φ x))

def literalStandardTestOfClosed21 (x : (L₀).ZMap Q T 0) :
    (L₀).Test Q T (literalStandardConeOfClosed21 φ x) := by
  rcases Q with ⟨Q⟩
  rcases T with ⟨T⟩
  exact literalConeTest31 φ Q T (literalClosedMatrix_mem21 φ x) (literalClosedMatrix_comm21 φ x)

theorem literalStandardTestOfClosed_first21 (x : (L₀).ZMap Q T 0) :
    (literalStandardTestOfClosed21 φ x).f = x := by
  rcases Q with ⟨Q⟩
  rcases T with ⟨T⟩
  apply Subtype.ext
  change (literalConeInput31 φ Q T (literalClosedMatrix_mem21 φ x)
    (literalClosedMatrix_comm21 φ x)).val = x.val
  exact literalClosedMatrix_value21 φ x

theorem literalStandardTestOfClosed_represents21 (x : (L₀).ZMap Q T 0) :
    (literalStandardTestOfClosed21 φ x).represents := by
  rcases Q with ⟨Q⟩
  rcases T with ⟨T⟩
  exact literalConeTest_represents31 φ Q T (literalClosedMatrix_mem21 φ x) (literalClosedMatrix_comm21 φ x)

theorem literalStandardCone_hasCone21 (x : (L₀).ZMap Q T 0) :
    Table.HasCone x (literalStandardConeOfClosed21 φ x) :=
  ⟨literalStandardTestOfClosed21 φ x,literalStandardTestOfClosed_first21 φ x,
    literalStandardTestOfClosed_represents21 φ x⟩

#print axioms literalStandardConeOfClosed21
#print axioms literalStandardTestOfClosed_first21
#print axioms literalStandardTestOfClosed_represents21
#print axioms literalStandardCone_hasCone21
end HigherReconstruction.PointRecovery.Morita.Z2
end
