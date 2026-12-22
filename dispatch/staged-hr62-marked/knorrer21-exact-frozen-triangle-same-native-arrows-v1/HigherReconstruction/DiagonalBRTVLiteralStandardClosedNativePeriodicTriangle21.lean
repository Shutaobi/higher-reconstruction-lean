import HigherReconstruction.DiagonalBRTVLiteralStandardConeOfClosed21
import HigherReconstruction.DiagonalBRTVNativeTestPeriodicTriangle21

/-! The frozen Triangle constructor on exactly the original chosen
closed arrow and on exactly the original represented standard Test.
No comparison of its Dist field with a geometric stable category
or of its connecting class with a pushout arrow is made here. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
universe u
variable {k A : Type u} [Field k] [CommRing A] (φ : k →+* A) {f : A}
private abbrev literalStandardClosedFrozenTriangleTable21 (φ : k →+* A) (f : A) :=
  (literal φ f).dg
local notation "L₀" => literalStandardClosedFrozenTriangleTable21 φ f
local notation "C₀" => actualNativeTestPeriodicCat31 (L₀)
local notation "gr" => actualNativeTestPeriodicGrade31 (L₀)
variable {Q T : Label f} (a : (L₀).ZMap Q T 0)
local notation "Z₀" => literalStandardConeOfClosed21 φ a
local notation "t₀" => literalStandardTestOfClosed21 φ a
local notation "h₀" => literalStandardTestOfClosed_represents21 φ a
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalStandardClosedNativePeriodicTriangle21 :
    (C₀).Triangle
      (gr Q T 0 (Table.degreeZero a)).val
      (gr T (Z₀) 0 (Table.degreeZero (t₀).i)).val
      (gr (Z₀) Q (0+1) (actualNativeTestConnectingClass31 (t₀) (h₀))).val := by
  have e : (gr Q T 0 (Table.degreeZero (t₀).f)).val =
      (gr Q T 0 (Table.degreeZero a)).val :=
    congrArg (fun b : (L₀).ZMap Q T 0 => (gr Q T 0 (Table.degreeZero b)).val)
      (literalStandardTestOfClosed_first21 φ a)
  have h := nativeTestPeriodicTriangle21 (t₀) (h₀)
  rw [e] at h
  exact h

#print axioms literalStandardClosedNativePeriodicTriangle21
end HigherReconstruction.PointRecovery.Morita.Z2
end
