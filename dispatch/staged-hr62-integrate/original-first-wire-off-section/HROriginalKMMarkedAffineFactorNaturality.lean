import HROriginalKMMarkedP1StandardBaseMap
import HROriginalKMMarkedAffineProductRead

/-! Actual scalar base-change of the freely marked affine coordinate
projection. Also read that same projection and scalar on affine test
schemes, before passing to their two standard projective charts. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedAffineProduct
open HROriginalKMPrincipalRingScheme HROriginalKMMarkedP1
universe u
variable {R B : Type u} [CommRing R] [CommRing B] {I : Type}

theorem markedAffineFactor_baseChange (s : R →+* B) (j : I) :
    markedAffineFactor B I j ≫ lineStdAffineMap s =
      exactSpecMap (MvPolynomial.map s : MvPolynomial I R →+* MvPolynomial I B) ≫
        markedAffineFactor R I j := by
  have h : (markedAffineFactorRead B I j).comp (lineAffineBaseMap s) =
      (MvPolynomial.map s).comp (markedAffineFactorRead R I j) := by
    apply MvPolynomial.ringHom_ext
    · intro t
      change lineRead MvPolynomial.C (MvPolynomial.X j) (MvPolynomial.map s (MvPolynomial.C t)) =
        MvPolynomial.map s (lineRead MvPolynomial.C (MvPolynomial.X j) (MvPolynomial.C t))
      simp only [MvPolynomial.map_C, lineRead_C]
    · intro k
      cases k
      change lineRead MvPolynomial.C (MvPolynomial.X j) (lineAffineBaseMap s (lineX R)) =
        MvPolynomial.map s (lineRead MvPolynomial.C (MvPolynomial.X j) (lineX R))
      rw [lineAffineBaseMap_x, lineRead_x, lineRead_x, MvPolynomial.map_X]
  simp only [markedAffineFactor, lineStdAffineMap, exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

theorem markedAffineEval_factor (s : R →+* B) (x : I → B) (j : I) :
    exactSpecMap (MvPolynomial.eval₂Hom s x) ≫ markedAffineFactor R I j =
      lineTestChart s (x j) := by
  have h : (MvPolynomial.eval₂Hom s x).comp (markedAffineFactorRead R I j) = lineRead s (x j) := by
    apply MvPolynomial.ringHom_ext
    · intro t
      change MvPolynomial.eval₂Hom s x (lineRead MvPolynomial.C (MvPolynomial.X j) (MvPolynomial.C t)) =
        lineRead s (x j) (MvPolynomial.C t)
      rw [lineRead_C, lineRead_C, MvPolynomial.eval₂Hom_C]
    · intro k
      cases k
      change MvPolynomial.eval₂Hom s x (lineRead MvPolynomial.C (MvPolynomial.X j) (lineX R)) =
        lineRead s (x j) (lineX R)
      rw [lineRead_x, lineRead_x, MvPolynomial.eval₂Hom_X']
  simp only [markedAffineFactor, lineTestChart, exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

theorem markedAffineEval_base (s : R →+* B) (x : I → B) :
    exactSpecMap (MvPolynomial.eval₂Hom s x) ≫ markedAffineToBase R I = exactSpecMap s := by
  have h : (MvPolynomial.eval₂Hom s x).comp (MvPolynomial.C : R →+* MvPolynomial I R) = s :=
    RingHom.ext fun r => MvPolynomial.eval₂Hom_C _ _ r
  simp only [markedAffineToBase, exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

#print axioms markedAffineFactor_baseChange
#print axioms markedAffineEval_factor
#print axioms markedAffineEval_base
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedAffineProduct
