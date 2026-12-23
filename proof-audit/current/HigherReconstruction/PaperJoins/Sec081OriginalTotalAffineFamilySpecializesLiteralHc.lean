import HigherReconstruction.PaperJoins.Sec081D5UniversalOriginalCartanParameter

/-! The single Cartan parameter cuts out one literal affine hypersurface over
K[s][[t]]. Specialization then completion gives the published H_c for every c.
Nothing here claims smoothness, flatness, or a theorem about the tilting
bundle. The original four marked affine coordinates (including t) are fixed. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine
open GenericDoubleRoot Singular Weyl MvPolynomial
universe u
variable {K : Type u} [Field K]

abbrev FamilyPoly81 (K : Type u) [Field K] := MvPolynomial Coord (FamilyDisk81 K)

def originalFamilyEquation81 : FamilyPoly81 K :=
  familyH (MvPolynomial.C ∘ (originalFamilyCartan81 (K:=K)))
    (MvPolynomial.X Coord.x) (MvPolynomial.X .y) (MvPolynomial.X .z)

def familyPolynomialAt81 (c : K) : FamilyPoly81 K →+* Poly K :=
  MvPolynomial.map (familyAt81 c)

theorem familyPolynomialAt_C81 (c : K) (x : FamilyDisk81 K) :
    familyPolynomialAt81 c (MvPolynomial.C x) = MvPolynomial.C (familyAt81 c x) := by
  simp [familyPolynomialAt81]

theorem familyPolynomialAt_X81 (c : K) (i : Coord) :
    familyPolynomialAt81 c (MvPolynomial.X i) = MvPolynomial.X i := by
  simp [familyPolynomialAt81]

theorem specializeOriginalFamilyEquation81 (c : K) :
    familyPolynomialAt81 c originalFamilyEquation81 = relation c := by
  have h : (familyPolynomialAt81 c) ∘ MvPolynomial.C ∘ originalFamilyCartan81 =
      MvPolynomial.C ∘ diskArc c := by
    funext i
    exact (familyPolynomialAt_C81 c (originalFamilyCartan81 i)).trans
      (congrArg MvPolynomial.C (specializeOriginalCartan81 c i))
  rw [originalFamilyEquation81,map_H,h,familyPolynomialAt_X81,
    familyPolynomialAt_X81,familyPolynomialAt_X81,relation]

/-- Exact equation in the original four-variable local chart, NOT only its zero set. -/
theorem completeOriginalFamilyEquationAt81 [CharZero K] (c : K) :
    embed (familyPolynomialAt81 c originalFamilyEquation81) = H_c c :=
  (congrArg embed (specializeOriginalFamilyEquation81 c)).trans (embed_relation c)

#print axioms specializeOriginalFamilyEquation81
#print axioms completeOriginalFamilyEquationAt81
end HigherReconstruction.D5Contact.Formal.Geometry.Affine
end