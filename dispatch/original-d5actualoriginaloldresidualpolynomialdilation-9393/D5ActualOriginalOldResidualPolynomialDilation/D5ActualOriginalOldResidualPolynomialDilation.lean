import D5ActualKMUniversalResidualBaseFlat
import D5ActualOriginalWireDilationCartanRead

/-! Residual dilation on the polynomial carrier of the actual 1818
chart. The factors for p and q have weights 3-r and r-2, respectively,
and their product is the same unit that scales the roots and U. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Weyl.HROriginalWireCartan
universe u
variable (K : Type u) [Field K]

def originalOldResidualDilationWeight (s : Kˣ) (r : Fin 5) : Bool → Kˣ
  | false => s^3 * (s⁻¹)^r.val
  | true => s^r.val * (s⁻¹)^2

theorem originalOldResidualDilationWeight_product (s : Kˣ) (r : Fin 5) :
    originalOldResidualDilationWeight K s r false *
      originalOldResidualDilationWeight K s r true = s := by
  have hr : (s⁻¹)^r.val * s^r.val = 1 := by
    rw [← mul_pow]
    simp
  have h2 : s^2 * (s⁻¹)^2 = 1 := by
    rw [← mul_pow]
    simp
  have h3 : s^3 = s * s^2 := pow_succ' s 2
  change (s^3 * (s⁻¹)^r.val) * (s^r.val * (s⁻¹)^2) = s
  calc
    _ = (s^3 * ((s⁻¹)^r.val * s^r.val)) * (s⁻¹)^2 := by ac_rfl
    _ = s^3 * (s⁻¹)^2 := by rw [hr, mul_one]
    _ = _ := by rw [h3, mul_assoc, h2, mul_one]

abbrev originalOldResidualDilationGround : K →+* OriginalResidualPolynomial K :=
  (MvPolynomial.C : OriginalResidualBase K →+* OriginalResidualPolynomial K).comp MvPolynomial.C

def originalOldResidualPolynomialDilation (s : Kˣ) (r : Fin 5) :
    OriginalResidualPolynomial K →+* OriginalResidualPolynomial K :=
  MvPolynomial.eval₂Hom
    ((MvPolynomial.C : OriginalResidualBase K →+* OriginalResidualPolynomial K).comp
      (originalOldCartanDilation K s))
    (fun b => originalOldResidualDilationGround K (originalOldResidualDilationWeight K s r b : K) *
      MvPolynomial.X b)

theorem originalOldResidualPolynomialDilation_C (s : Kˣ) (r : Fin 5) (b : OriginalResidualBase K) :
    originalOldResidualPolynomialDilation K s r (MvPolynomial.C b) =
      MvPolynomial.C (originalOldCartanDilation K s b) :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem originalOldResidualPolynomialDilation_X (s : Kˣ) (r : Fin 5) (b : Bool) :
    originalOldResidualPolynomialDilation K s r (MvPolynomial.X b) =
      originalOldResidualDilationGround K (originalOldResidualDilationWeight K s r b : K) *
        MvPolynomial.X b :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem originalOldResidualPolynomialDilation_product (s : Kˣ) (r : Fin 5) :
    originalOldResidualPolynomialDilation K s r (MvPolynomial.X false * MvPolynomial.X true) =
      originalOldResidualDilationGround K (s : K) * (MvPolynomial.X false * MvPolynomial.X true) := by
  let g := originalOldResidualDilationGround K
  let p := originalOldResidualDilationWeight K s r false
  let q := originalOldResidualDilationWeight K s r true
  have h : g (p : K) * g (q : K) = g (s : K) :=
    ((map_mul g (p : K) (q : K)).symm).trans
      (congrArg g (congrArg (fun z : Kˣ => (z : K)) (originalOldResidualDilationWeight_product K s r)))
  rw [map_mul, originalOldResidualPolynomialDilation_X, originalOldResidualPolynomialDilation_X]
  change (g (p : K) * MvPolynomial.X false) * (g (q : K) * MvPolynomial.X true) =
    g (s : K) * (MvPolynomial.X false * MvPolynomial.X true)
  calc
    _ = (g (p : K) * g (q : K)) * (MvPolynomial.X false * MvPolynomial.X true) := by ac_rfl
    _ = _ := by rw [h]

#print axioms originalOldResidualDilationWeight_product
#print axioms originalOldResidualPolynomialDilation_C
#print axioms originalOldResidualPolynomialDilation_X
#print axioms originalOldResidualPolynomialDilation_product
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
end
