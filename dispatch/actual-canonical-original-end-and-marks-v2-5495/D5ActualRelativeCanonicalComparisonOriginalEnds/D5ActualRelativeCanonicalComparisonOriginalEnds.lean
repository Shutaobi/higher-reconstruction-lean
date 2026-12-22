import D5ActualRelativeCanonicalComparisonMarkedOnOpen
import D5ActualRelativeSectionUnitMarkedSummand

/-! All old morphisms, hence each old vertex projector and arrow,
have one canonical pullback on either genuine bundle. Comparison
of the two bundles intertwines those very same old morphisms. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}} {g : Y ⟶ X} {U : X.Modules} {V₀ Vt : Y.Modules}
variable (η : NativeActualRelativeSectionUnit g U V₀)
variable (θ : NativeActualRelativeSectionUnit g U Vt)
variable (hη : η.IsCanonicalPullbackUnit) (hθ : θ.IsCanonicalPullbackUnit)

def pullOriginalEndArrow (f : End U) : End V₀ :=
  η.fromCanonical (η.precomposeOriginalModule f) hη

theorem pullOriginalEndArrow_reads (f : End U) (S : X.Opens) (x : chartSections S U) :
    (η.pullOriginalEndArrow hη f).val.app (op (g ⁻¹ᵁ S)) (η.nat.app (op S) x) =
      η.nat.app (op S) (f.val.app (op S) x) :=
  congrArg (fun ξ : NativeActualRelativeSectionUnit g U V₀ => ξ.nat.app (op S) x)
    (η.fromCanonical_reads (η.precomposeOriginalModule f) hη)

theorem canonicalComparison_intertwines_originalEndArrow (f : End U) :
    η.pullOriginalEndArrow hη f ≫ (η.canonicalComparison θ hη hθ).hom =
      (η.canonicalComparison θ hη hθ).hom ≫ θ.pullOriginalEndArrow hθ f := by
  apply (hη Vt).1
  apply eq_of_nat
  ext S x
  let C := η.canonicalComparison θ hη hθ
  let W := g ⁻¹ᵁ S.unop
  change C.hom.val.app (op W) ((η.pullOriginalEndArrow hη f).val.app (op W) (η.nat.app S x)) =
    (θ.pullOriginalEndArrow hθ f).val.app (op W) (C.hom.val.app (op W) (η.nat.app S x))
  let x' : chartSections S.unop U := f.val.app S x
  calc
    _ = C.hom.val.app (op W) (η.nat.app S x') :=
      congrArg (fun z : chartSections W V₀ => C.hom.val.app (op W) z)
        (pullOriginalEndArrow_reads η hη f S.unop x)
    _ = θ.nat.app S x' :=
      canonicalComparison_hom_app_reads η θ hη hθ S.unop x'
    _ = (θ.pullOriginalEndArrow hθ f).val.app (op W) (θ.nat.app S x) :=
      (pullOriginalEndArrow_reads θ hθ f S.unop x).symm
    _ = _ :=
      congrArg (fun z : chartSections W Vt => (θ.pullOriginalEndArrow hθ f).val.app (op W) z)
        (canonicalComparison_hom_app_reads η θ hη hθ S.unop x).symm

#print axioms pullOriginalEndArrow
#print axioms pullOriginalEndArrow_reads
#print axioms canonicalComparison_intertwines_originalEndArrow
end HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
end
