import D5ActualRelativeSectionUnitMarkedSummand
import D5ActualStructureModuleUnitNormalization

/-! Extract and reinsert the actual sheaf arrows on the original
marked summands. The order of the two endpoint idempotents follows
composition in CategoryTheory.End, not the written order of ≫. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine

open AlgebraicGeometry CategoryTheory

universe u

namespace NativeActualMarkedModuleSummand

variable {X : Scheme.{u}} {T : X.Modules} {ea eb : End T}
variable (A : NativeActualMarkedModuleSummand T ea)
  (B : NativeActualMarkedModuleSummand T eb)

def cornerExtract (z : End T) : A.summand ⟶ B.summand :=
  A.incl ≫ z ≫ B.proj

def cornerReinsert (g : A.summand ⟶ B.summand) : End T :=
  End.of (A.proj ≫ g ≫ B.incl)

theorem cornerExtract_reinsert (g : A.summand ⟶ B.summand) :
    cornerExtract A B (cornerReinsert A B g) = g := by
  change A.incl ≫ (A.proj ≫ g ≫ B.incl) ≫ B.proj = g
  calc
    _ = (A.incl ≫ A.proj) ≫ g ≫ (B.incl ≫ B.proj) := by simp only [Category.assoc]
    _ = _ := by rw [A.split, B.split, Category.id_comp, Category.comp_id]

theorem cornerReinsert_extract (z : End T) :
    cornerReinsert A B (cornerExtract A B z) = eb * z * ea := by
  change A.proj ≫ (A.incl ≫ z ≫ B.proj) ≫ B.incl = ea ≫ z ≫ eb
  calc
    _ = (A.proj ≫ A.incl) ≫ z ≫ (B.proj ≫ B.incl) := by simp only [Category.assoc]
    _ = _ := by rw [A.mark, B.mark]

end NativeActualMarkedModuleSummand

variable {X : Scheme.{u}} {T : X.Modules}
variable (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)

def nativeSameFMarkedCornerVertex : Option Unit → End T
  | none => End.of (p ≫ j)
  | some _ => 1 - End.of (p ≫ j)

def nativeSameFMarkedCornerSummand (split : j ≫ p = 𝟙 _)
    (S : NativeActualMarkedModuleSummand T (1 - End.of (p ≫ j))) (i : Option Unit) :
    NativeActualMarkedModuleSummand T (nativeSameFMarkedCornerVertex j p i) :=
  match i with
  | none => { summand := nativeStructureModule X, incl := j, proj := p, split := split, mark := rfl }
  | some _ => S

#print axioms NativeActualMarkedModuleSummand.cornerExtract_reinsert
#print axioms NativeActualMarkedModuleSummand.cornerReinsert_extract
#print axioms nativeSameFMarkedCornerSummand
end HigherReconstruction.D5ActualAffine
end
