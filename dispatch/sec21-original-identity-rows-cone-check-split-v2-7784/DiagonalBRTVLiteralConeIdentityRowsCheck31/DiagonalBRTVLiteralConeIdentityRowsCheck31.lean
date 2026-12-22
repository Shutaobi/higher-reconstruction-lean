import HigherReconstruction.DiagonalBRTVLiteralConeTestRepresents31

/-! The identity of the true original standard cone is obtained by
grafting its two actual rows under the same native Test.check.
This file neither chooses a lift up to boundary nor uses a replacement
cone. The row and the check injectivity are separate from assembly. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open DiagonalTriangle
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] {f : A}

private abbrev literalConeIdRowsTable31 (φ : k →+* A) (f : A) := (literal φ f).dg

abbrev literalConeIdDomain31 (φ : k →+* A) (Q T : Factor A f)
    {g : Matrix T.size.idx Q.size.idx A}
    (h : g ∈ Q.size.entries T.size A 0) (hg : T.D*g=g*Q.D) :=
  mappingCone (Table.post (ULift.up (Factor.literalConeFactor31 Q T g h hg) : Label f)
    (literalConeTest31 φ Q T h hg).f)

variable (φ : k →+* A) (Q T : Factor A f) {g : Matrix T.size.idx Q.size.idx A}
  (h : g ∈ Q.size.entries T.size A 0) (hg : T.D*g=g*Q.D)
local notation "L₀" => literalConeIdRowsTable31 φ f
local notation "C₀" => (ULift.up (Factor.literalConeFactor31 Q T g h hg) : Label f)
local notation "t₀" => literalConeTest31 φ Q T h hg
local notation "D₀" => literalConeIdDomain31 φ Q T h hg
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def literalConeIdReadRows31 : (D₀).X 0 :=
  (literalConeRowLeft31 φ Q T h hg (C₀) 0 ((L₀).id (C₀)),
   literalConeRowRight31 φ Q T h hg (C₀) 0 ((L₀).id (C₀)))

theorem literalConeIdReadRows_check31 :
    ((t₀).check (C₀)).app 0 (literalConeIdReadRows31 φ Q T h hg) = (L₀).id (C₀) := by
  rw [literalConeTest_check_rows31]
  apply Subtype.ext
  ext i j
  cases i with
  | inl i => rfl
  | inr i => rfl

theorem literalConeCheck_injective31 (U : Label f) (n : ℤ) :
    Function.Injective (((t₀).check U).app n) := by
  intro x y e
  exact (literalConeRowJoin_bij31 φ Q T h hg U n).injective
    ((literalConeTest_check_rows31 φ Q T h hg U n x).symm.trans
      (e.trans (literalConeTest_check_rows31 φ Q T h hg U n y)))

#print axioms literalConeIdReadRows31
#print axioms literalConeIdReadRows_check31
#print axioms literalConeCheck_injective31
end HigherReconstruction.PointRecovery.Morita.Z2
end
