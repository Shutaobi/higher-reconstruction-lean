import HigherReconstruction.PaperJoins.Sec081ActualGlobalPureTensorEndEqualsSameCanonicalUnitPull
import D5ActualRelativeSectionUnitCanonicalComposite

/-! Compose exact sectionwise reads of two actual pullback units. This
generic two-unit lemma avoids elaborating a four-unit geometric
telescope at every proof. All operations refer to the specified η. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 600000
variable {X Y Z : Scheme.{u}}
variable {A : X.Modules} {B : Y.Modules} {C : Z.Modules}
variable {g : Y⟶X} {h : Z⟶Y}

def ActualUnitEndRead81 (η : NativeActualRelativeSectionUnit g A B) (f : End A) (F : End B) : Prop :=
  ∀ (W : X.Opens) (x : chartSections W A),
    evalLinear (g⁻¹ᵁ W) B F (η.nat.app (op W) x)=η.nat.app (op W) (evalLinear W A f x)

theorem actualUnitEndReadAlongComposite81
    (η : NativeActualRelativeSectionUnit g A B) (θ : NativeActualRelativeSectionUnit h B C)
    (f : End A) (F : End B) (G : End C)
    (rη : ActualUnitEndRead81 η f F) (rθ : ActualUnitEndRead81 θ F G) :
    ActualUnitEndRead81 (η.alongComposite θ) f G := by
  intro W x
  change evalLinear (h⁻¹ᵁ (g⁻¹ᵁ W)) C G (θ.nat.app (op (g⁻¹ᵁ W)) (η.nat.app (op W) x)) =
    θ.nat.app (op (g⁻¹ᵁ W)) (η.nat.app (op W) (evalLinear W A f x))
  exact (rθ (g⁻¹ᵁ W) (η.nat.app (op W) x)).trans
    (congrArg (θ.nat.app (op (g⁻¹ᵁ W))) (rη W x))

theorem actualUnitEndReadTransport81 {g' : Y⟶X} (same : g=g')
    (η : NativeActualRelativeSectionUnit g A B) (f : End A) (F : End B)
    (r : ActualUnitEndRead81 η f F) :
    ActualUnitEndRead81 ((same ▸ η) : NativeActualRelativeSectionUnit g' A B) f F := by
  cases same
  exact r

theorem actualUnitEndReadDeterminesSameCanonicalMap81
    (η : NativeActualRelativeSectionUnit g A B) (hc : η.IsCanonicalPullbackUnit)
    (f : End A) (F : End B) (r : ActualUnitEndRead81 η f F) :
    F=η.originalCanonicalEndRingHom81 hc f := by
  apply (hc B).1
  apply NativeActualRelativeSectionUnit.eq_of_nat
  ext W z
  exact (r W.unop z).trans ((η.originalCanonicalLiftOfEnd_reads81 hc f W.unop z).symm)

#print axioms actualUnitEndReadAlongComposite81
#print axioms actualUnitEndReadTransport81
#print axioms actualUnitEndReadDeterminesSameCanonicalMap81
end HigherReconstruction.D5ActualAffine
end
