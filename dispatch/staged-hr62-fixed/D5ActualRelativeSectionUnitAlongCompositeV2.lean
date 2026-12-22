import D5ActualRelativeSectionUnit
import Mathlib.CategoryTheory.Whiskering

/-! Compose genuine semilinear section units over successive
scheme maps, using the literal composite preimages and actual
app maps. Nothing about affineness or extension of scalars is
being inferred from naturality alone. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y Z : Scheme.{u}} {g : Y ⟶ X} {h : Z ⟶ Y}
variable {T : X.Modules} {T' : Y.Modules} {T'' : Z.Modules}

def alongComposite (η : NativeActualRelativeSectionUnit g T T')
    (θ : NativeActualRelativeSectionUnit h T' T'') :
    NativeActualRelativeSectionUnit (h ≫ g) T T'' where
  nat := η.nat ≫ Functor.whiskerLeft (TopologicalSpace.Opens.map g.base).op θ.nat
  smul_app W r x := by
    let V := g ⁻¹ᵁ W
    let y : chartSections V T' := η.nat.app (op W) x
    let z : chartSections (h ⁻¹ᵁ V) T'' := θ.nat.app (op V) y
    let b : chartRing V := (g.app W).hom r
    let d : chartRing (h ⁻¹ᵁ V) := (h.app V).hom b
    have first : η.nat.app (op W) (r • x) = b • y := η.smul_app W r x
    change θ.nat.app (op V) (η.nat.app (op W) (r • x)) = d • z
    rw [first]
    exact θ.smul_app V b y

theorem alongComposite_reads (η : NativeActualRelativeSectionUnit g T T')
    (θ : NativeActualRelativeSectionUnit h T' T'') (W : X.Opens) (x : chartSections W T) :
    (η.alongComposite θ).nat.app (op W) x =
      θ.nat.app (op (g ⁻¹ᵁ W)) (η.nat.app (op W) x) := rfl

#print axioms alongComposite
#print axioms alongComposite_reads
end HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
end
