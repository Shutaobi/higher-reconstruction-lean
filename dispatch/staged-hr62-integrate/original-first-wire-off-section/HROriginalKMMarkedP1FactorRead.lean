import HROriginalKMMarkedP1TestMap

/-! Native affine test chart maps composed with actual ring pullbacks:
composition reads the same coefficient and variable under the given
ring map, including the choice of standard chart. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open HROriginalKMPrincipalRingScheme
universe u
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]

theorem lineRead_natural (f : A →+* B) (p : R →+* A) (x : A) :
    f.comp (lineRead p x) = lineRead (f.comp p) (f x) := by
  apply MvPolynomial.ringHom_ext
  · intro t
    change f (lineRead p x (MvPolynomial.C t)) = lineRead (f.comp p) (f x) (MvPolynomial.C t)
    rw [lineRead_C, lineRead_C]
    rfl
  · intro t
    cases t
    change f (lineRead p x (lineX R)) = lineRead (f.comp p) (f x) (lineX R)
    rw [lineRead_x, lineRead_x]

theorem lineTestFactor_natural (f : A →+* B) (p : R →+* A) (x : A) (b : Bool) :
    exactSpecMap f ≫ (lineTestChart p x ≫ lineInclude R b) =
      lineTestChart (f.comp p) (f x) ≫ lineInclude R b := by
  rw [← Category.assoc]
  simp only [lineTestChart, exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, lineRead_natural]

#print axioms lineRead_natural
#print axioms lineTestFactor_natural
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
