import D5GeoKMW4AmbientProduct
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
Four *literal* projective factor maps of the universal original D5 dense graph
at the v=1 chart. For j=1,2,3,4 the numerator pair is
[y′ : ∏_{i>j} ℓ_i], using the original Katz–Morrison labels. The fourth W4
patch takes D(u) in each of the first three factors and D(v) in the fourth.
The chosen denominator is proved invertible, and each affine ratio is
compared with the independently constructed γ₄. No global product
identification or theorem about the completed special fiber is postulated.

Needs the exact ProjectiveSpectrum.Basic and MvPolynomial.Homogeneous
object closures in the fixed PC environment. The geometric import tree
must be verified before this candidate can be subjected to strict Lean.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4Universal
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
variable (K : Type u) [Field K]

attribute [local instance] MvPolynomial.gradedAlgebra

local instance projOldRing : CommRing (OldVChart K) :=
  Ideal.Quotient.commRing (oldVChartIdeal K)
local instance projOldModule : Module (OldVChart K) (OldVChart K) :=
  @Semiring.toModule (OldVChart K) (Ideal.Quotient.semiring (oldVChartIdeal K))
local instance projOldAction : DistribMulAction (OldVChart K) (OldVChart K) :=
  (projOldModule K).toDistribMulAction

abbrev w4ProjPoly := MvPolynomial Bool (OldVChart K)
abbrev w4ProjGrade := MvPolynomial.homogeneousSubmodule Bool (OldVChart K)
abbrev w4OriginalP1 : Scheme.{u} := Proj (w4ProjGrade K)
abbrev w4ProjDenseSource : Scheme.{u} := Spec (CommRingCat.of (OldVDense K))

/-- False denotes the *first* homogeneous coordinate u; true denotes v. -/
def w4ProjDenominator : W4ProjectiveRatio → Bool
  | .xi1 => false
  | .xi2 => false
  | .xi3 => false
  | .eta4 => true

def w4ProjOldRatio : W4ProjectiveRatio → OldVar
  | .xi1 => .xi1
  | .xi2 => .xi2
  | .xi3 => .xi3
  | .eta4 => .eta4

private def w4ProjTail : W4ProjectiveRatio → OldVDense K
  | .xi1 => gCoeff K (ell K 1) * gCoeff K (ell K 2) *
      gCoeff K (ell K 3) * gCoeff K (ell K 4)
  | .xi2 => gCoeff K (ell K 2) * gCoeff K (ell K 3) * gCoeff K (ell K 4)
  | .xi3 => gCoeff K (ell K 3) * gCoeff K (ell K 4)
  | .eta4 => gCoeff K (ell K 4)

def w4ProjDenseValue (j : W4ProjectiveRatio) : Bool → OldVDense K
  | false => gY K
  | true => w4ProjTail K j

def w4ProjDenseDenomInv : W4ProjectiveRatio → OldVDense K
  | .xi1 => gInvY K
  | .xi2 => gInvY K
  | .xi3 => gInvY K
  | .eta4 => gInvL5 K

theorem w4ProjDenseDenom_mul_inv [CharZero K] (j : W4ProjectiveRatio) :
    w4ProjDenseValue K j (w4ProjDenominator j) * w4ProjDenseDenomInv K j = 1 := by
  cases j
  · exact universal_w4_old_dense_y_unit K
  · exact universal_w4_old_dense_y_unit K
  · exact universal_w4_old_dense_y_unit K
  · exact universal_w4_old_dense_l5_unit K

theorem w4ProjDense_ratio_is_original_gamma (j : W4ProjectiveRatio) :
    w4ActualDenseGamma K (bVar K (w4ProjOldRatio j)) =
      w4ProjDenseValue K j (!(w4ProjDenominator j)) * w4ProjDenseDenomInv K j := by
  change MvPolynomial.eval₂Hom (gCoeff K) (w4DenseGammaVar K)
    (MvPolynomial.X (w4ProjOldRatio j)) = _
  rw [MvPolynomial.eval₂Hom_X']
  cases j <;> rfl

private def w4ProjDenseRead : OldVDense K →+* Γ(w4ProjDenseSource K, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (OldVDense K))).inv.hom

def w4ProjDenseGlobalSections (j : W4ProjectiveRatio) :
    w4ProjPoly K →+* Γ(w4ProjDenseSource K, ⊤) :=
  (w4ProjDenseRead K).comp (MvPolynomial.eval₂Hom (oldVOpen K) (w4ProjDenseValue K j))

theorem w4ProjDenseGlobalSections_X (j : W4ProjectiveRatio) (b : Bool) :
    w4ProjDenseGlobalSections K j (MvPolynomial.X b) = w4ProjDenseRead K (w4ProjDenseValue K j b) := by
  rw [w4ProjDenseGlobalSections, RingHom.comp_apply, MvPolynomial.eval₂Hom_X']

private theorem w4ProjX_homogeneous (b : Bool) :
    (MvPolynomial.X b : w4ProjPoly K) ∈ w4ProjGrade K 1 :=
  MvPolynomial.isHomogeneous_X (OldVChart K) b

private theorem w4ProjDenom_isUnit [CharZero K] (j : W4ProjectiveRatio) :
    IsUnit (w4ProjDenseGlobalSections K j (MvPolynomial.X (w4ProjDenominator j))) := by
  rw [w4ProjDenseGlobalSections_X]
  exact (isUnit_iff_exists_inv.mpr
    ⟨w4ProjDenseDenomInv K j, w4ProjDenseDenom_mul_inv K j⟩).map (w4ProjDenseRead K)

private theorem w4ProjDenseIrrelevant_eq_top [CharZero K] (j : W4ProjectiveRatio) :
    (HomogeneousIdeal.irrelevant (w4ProjGrade K)).toIdeal.map
      (w4ProjDenseGlobalSections K j) = ⊤ := by
  let J := (HomogeneousIdeal.irrelevant (w4ProjGrade K)).toIdeal
  let f := w4ProjDenseGlobalSections K j
  let a : w4ProjPoly K := MvPolynomial.X (w4ProjDenominator j)
  have ha : a ∈ J := by
    have hg : a ∈ w4ProjGrade K 1 := w4ProjX_homogeneous K (w4ProjDenominator j)
    simpa [-ZeroMemClass.coe_eq_zero, J,
      DirectSum.decompose_of_mem_ne (w4ProjGrade K) hg (by decide : (1 : ℕ) ≠ 0)]
  have hm : f a ∈ J.map f := Ideal.mem_map_of_mem f ha
  obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.mp (w4ProjDenom_isUnit K j)
  change f a * z = 1 at hz
  apply (Ideal.eq_top_iff_one _).mpr
  exact (mul_comm z (f a)).trans hz ▸ Ideal.mul_mem_left _ z hm

/-- The genuine j-th projective factor of the old dense graph. -/
def w4DenseProjectiveFactor [CharZero K] (j : W4ProjectiveRatio) :
    w4ProjDenseSource K ⟶ w4OriginalP1 K :=
  Proj.fromOfGlobalSections (w4ProjGrade K) (w4ProjDenseGlobalSections K j)
    (w4ProjDenseIrrelevant_eq_top K j)

abbrev w4ProjectiveFactorOpen (j : W4ProjectiveRatio) : (w4OriginalP1 K).Opens :=
  Proj.basicOpen (w4ProjGrade K) (MvPolynomial.X (w4ProjDenominator j))

theorem w4DenseProjectiveFactor_preimage [CharZero K] (j : W4ProjectiveRatio) :
    w4DenseProjectiveFactor K j ⁻¹ᵁ w4ProjectiveFactorOpen K j = ⊤ := by
  change (Proj.fromOfGlobalSections (w4ProjGrade K) (w4ProjDenseGlobalSections K j)
    (w4ProjDenseIrrelevant_eq_top K j)) ⁻¹ᵁ
    Proj.basicOpen (w4ProjGrade K) (MvPolynomial.X (w4ProjDenominator j)) = ⊤
  rw [Proj.fromOfGlobalSections_preimage_basicOpen _ _ _ (by decide : 0 < (1 : ℕ))
    (w4ProjX_homogeneous K (w4ProjDenominator j))]
  exact (w4ProjDenseSource K).basicOpen_of_isUnit (w4ProjDenom_isUnit K j)

/-- Actual lift to the corresponding standard projective open. -/
def w4DenseProjectiveFactorToOpen [CharZero K] (j : W4ProjectiveRatio) :
    w4ProjDenseSource K ⟶ (w4ProjectiveFactorOpen K j).toScheme :=
  IsOpenImmersion.lift (w4ProjectiveFactorOpen K j).ι (w4DenseProjectiveFactor K j) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    change x ∈ w4DenseProjectiveFactor K j ⁻¹ᵁ w4ProjectiveFactorOpen K j
    rw [w4DenseProjectiveFactor_preimage]
    exact Set.mem_univ x)

theorem w4DenseProjectiveFactorToOpen_fac [CharZero K] (j : W4ProjectiveRatio) :
    w4DenseProjectiveFactorToOpen K j ≫ (w4ProjectiveFactorOpen K j).ι =
      w4DenseProjectiveFactor K j :=
  IsOpenImmersion.lift_fac _ _ _

#print axioms w4ProjDenseDenom_mul_inv
#print axioms w4ProjDense_ratio_is_original_gamma
#print axioms w4DenseProjectiveFactor_preimage
#print axioms w4DenseProjectiveFactorToOpen_fac

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4Universal
end
