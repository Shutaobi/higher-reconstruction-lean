import HigherReconstruction.HHBarCharPrismPrincipalJetMap31
import HigherReconstruction.HHBarCharPrismLiteralRelativeJetRing
import HigherReconstruction.HHBarCharPolyQuasi
import HigherReconstruction.HHBarCharSplicePolynomial

/-! The original erased-coordinate division is a polynomial-linear map
on the same oriented homogeneous Hom. It has an actual literal jet map
and keeps the original coefficient read at its chosen representative.
No mixed differential commutation is asserted. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.Omission

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients Polys
open HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.Characteristic.DiagonalBar.Prism

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I}
variable (M : Omission T b) (S : Finset I) (h : S ⊆ T) (i j : Bool) (a : I) (ha : a ∉ S) (n : ℤ)

def originalPolyCoordinateDivision31 :
    (M.morphisms i j S h).X n →ₗ[_root_.Polynomial k] (M.morphisms i j S h).X n where
  toFun x := ⟨fun t => quotient k a (x.val t), (Poly.left x.property.1 (quotient k a)), fun t => by
    apply good_divisor ha
    rw [quotient_exact]
    exact (good k S n).sub_mem (x.property.2 t) (good_wipe a (x.property.2 t))⟩
  map_add' x y := by
    apply Subtype.ext
    funext t
    exact (quotient k a).map_add (x.val t) (y.val t)
  map_smul' c x := by
    apply Subtype.ext
    funext t
    change quotient k a (c.eval t • x.val t) = c.eval t • quotient k a (x.val t)
    exact (quotient k a).map_smul (c.eval t) (x.val t)

theorem originalPolyCoordinateDivision_eq31 (x : (M.morphisms i j S h).X n) (t : k) :
    coord k a • (M.originalPolyCoordinateDivision31 S h i j a ha n x).val t =
      x.val t - wipe k a (x.val t) :=
  quotient_exact a (x.val t)

theorem originalPolyCoordinateDivision_extract31 [Infinite k]
    (x : (M.morphisms i j S h).X n) (r : ℕ) :
    Splice.extract k (ordinary k I) r (M.originalPolyCoordinateDivision31 S h i j a ha n x).val =
      quotient k a (Splice.extract k (ordinary k I) r x.val) :=
  Splice.extract_map (quotient k a) x.property.1 r

def literalPolyJetCoordinateDivision31 (N : ℕ) :
    principalScalarTerm31 (M.morphisms i j S h) (_root_.Polynomial.X ^ N) n →ₗ[RelativeJetRing k N]
      principalScalarTerm31 (M.morphisms i j S h) (_root_.Polynomial.X ^ N) n :=
  principalScalarJetTermMap31 (M.morphisms i j S h) (M.morphisms i j S h)
    (_root_.Polynomial.X ^ N) n n (M.originalPolyCoordinateDivision31 S h i j a ha n)

theorem literalPolyJetCoordinateDivision_mk31 (N : ℕ) (x : (M.morphisms i j S h).X n) :
    M.literalPolyJetCoordinateDivision31 S h i j a ha n N
        (principalScalarReduction31 (M.morphisms i j S h) (_root_.Polynomial.X ^ N) n x) =
      principalScalarReduction31 (M.morphisms i j S h) (_root_.Polynomial.X ^ N) n
        (M.originalPolyCoordinateDivision31 S h i j a ha n x) :=
  principalScalarJetTermMap_mk31 (M.morphisms i j S h) (M.morphisms i j S h)
    (_root_.Polynomial.X ^ N) n n (M.originalPolyCoordinateDivision31 S h i j a ha n) x

theorem literalPolyJetCoordinateDivision_coeffRep31 [Infinite k] (N : ℕ) (x : (M.morphisms i j S h).X n) :
    ∃ w : (M.morphisms i j S h).X n,
      M.literalPolyJetCoordinateDivision31 S h i j a ha n N
          (principalScalarReduction31 (M.morphisms i j S h) (_root_.Polynomial.X ^ N) n x) =
        principalScalarReduction31 (M.morphisms i j S h) (_root_.Polynomial.X ^ N) n w ∧
      ∀ r : Fin N, Splice.extract k (ordinary k I) r.val w.val =
        quotient k a (Splice.extract k (ordinary k I) r.val x.val) :=
  ⟨M.originalPolyCoordinateDivision31 S h i j a ha n x,
    M.literalPolyJetCoordinateDivision_mk31 S h i j a ha n N x,
    fun r => M.originalPolyCoordinateDivision_extract31 S h i j a ha n x r.val⟩

#print axioms originalPolyCoordinateDivision_eq31
#print axioms originalPolyCoordinateDivision_extract31
#print axioms literalPolyJetCoordinateDivision_mk31
#print axioms literalPolyJetCoordinateDivision_coeffRep31
end HigherReconstruction.Characteristic.K.Axis.Omission
