import HigherReconstruction.DiagonalBRTVLiteralStandardBlockCone31
import HigherReconstruction.DiagonalBRTVLiteralConeRawRowJoin31
import HigherReconstruction.DiagonalBRTVEntryFormula

/-! Literal native cochain rows with exactly the cone's split
grading: Y at n and X at n+1, no replacement model. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] (φ : k →+* A) {f : A}
variable (Q T : Factor A f) {g : Matrix T.size.idx Q.size.idx A}
  (h : g ∈ Q.size.entries T.size A 0) (hg : T.D*g=g*Q.D)
variable (U : Label f)
private abbrev literalConeRowsTable31 (φ : k →+* A) (f : A) := (literal φ f).dg
local notation "L₀" => literalConeRowsTable31 φ f
local notation "Q₀" => (ULift.up Q : Label f)
local notation "T₀" => (ULift.up T : Label f)
local notation "C₀" => (ULift.up (Factor.literalConeFactor31 Q T g h hg) : Label f)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def literalConeRowJoin31 (n : ℤ) (a : ((L₀).hom U (T₀)).X n) (b : ((L₀).hom U (Q₀)).X (n+1)) :
    ((L₀).hom U (C₀)).X n := by
  refine ⟨literalConeRawRowJoin31 (raw φ a) (raw φ b),?_⟩
  apply (U.down.size.parity (Factor.literalConeShape31 Q T) A _ n).mpr
  rintro (y|y) x e
  · exact (U.down.size.parity T.size A _ n).mp a.property y x e
  · exact (U.down.size.parity Q.size A _ (n+1)).mp b.property y x (by
      change (n+(Q.size.w y+1))%2 ≠ U.down.size.w x%2 at e
      omega)

def literalConeRowLeft31 (n : ℤ) (a : ((L₀).hom U (C₀)).X n) : ((L₀).hom U (T₀)).X n := by
  refine ⟨Matrix.of (fun x y => raw φ a (Sum.inl x) y),?_⟩
  apply (U.down.size.parity T.size A _ n).mpr
  intro x y e
  exact (U.down.size.parity (Factor.literalConeShape31 Q T) A _ n).mp a.property (Sum.inl x) y e

def literalConeRowRight31 (n : ℤ) (a : ((L₀).hom U (C₀)).X n) : ((L₀).hom U (Q₀)).X (n+1) := by
  refine ⟨Matrix.of (fun x y => raw φ a (Sum.inr x) y),?_⟩
  apply (U.down.size.parity Q.size A _ (n+1)).mpr
  intro x y e
  apply (U.down.size.parity (Factor.literalConeShape31 Q T) A _ n).mp a.property (Sum.inr x) y
  change (n+(Q.size.w x+1))%2 ≠ U.down.size.w y%2
  omega

theorem literalConeRowJoin_bij31 (n : ℤ) :
    Function.Bijective (fun x : ((L₀).hom U (T₀)).X n × ((L₀).hom U (Q₀)).X (n+1) =>
      literalConeRowJoin31 φ Q T h hg U n x.1 x.2) := by
  constructor
  · intro x y e
    exact Prod.ext (congrArg (literalConeRowLeft31 φ Q T h hg U n) e)
      (congrArg (literalConeRowRight31 φ Q T h hg U n) e)
  · intro a
    refine ⟨(literalConeRowLeft31 φ Q T h hg U n a,literalConeRowRight31 φ Q T h hg U n a),?_⟩
    apply Subtype.ext
    ext x y
    cases x <;> rfl

#print axioms literalConeRowJoin31
#print axioms literalConeRowLeft31
#print axioms literalConeRowRight31
#print axioms literalConeRowJoin_bij31
end HigherReconstruction.PointRecovery.Morita.Z2
end
