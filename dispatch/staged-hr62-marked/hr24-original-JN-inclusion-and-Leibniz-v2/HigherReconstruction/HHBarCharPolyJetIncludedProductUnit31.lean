import HigherReconstruction.HHBarCharPolyJetIncludedRep31
import HigherReconstruction.HHBarCharPolyJetProduct31
import HigherReconstruction.HHBarCharPrismPrincipalJetMap31

/-! Product and the two original diagonal units for the same descended
term map, independently of the cone/quasi argument and Hochschild. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.Omission
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients
open HigherReconstruction.Characteristic.DiagonalBar.Prism

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I}

def literalPolyJetIncludePTerm31 (M : Omission T b) (i j : Bool) (N : ℕ) (n : ℤ) :
    M.literalPolyJetHomTerm31 T (Finset.Subset.refl T) i j N n →ₗ[RelativeJetRing k N]
      M.literalPolyJetHomTerm31 (∅ : Finset I) (Finset.empty_subset T) i j N n :=
  principalScalarJetTermMap31 (M.reducedP i j) (M.fullP i j) (_root_.Polynomial.X ^ N) n n
    ((M.includeP i j).app n)

theorem literalPolyJetIncludePTerm_mk31 (M : Omission T b) (i j : Bool) (N : ℕ)
    (n : ℤ) (x : (M.reducedP i j).X n) :
    M.literalPolyJetIncludePTerm31 i j N n
        (principalScalarReduction31 (M.reducedP i j) (_root_.Polynomial.X ^ N) n x) =
      principalScalarReduction31 (M.fullP i j) (_root_.Polynomial.X ^ N) n ((M.includeP i j).app n x) :=
  principalScalarJetTermMap_mk31 (M.reducedP i j) (M.fullP i j) (_root_.Polynomial.X ^ N) n n
    ((M.includeP i j).app n) x

theorem literalPolyJetIncluded_unit31 (M : Omission T b) (i : Bool) (N : ℕ) :
    M.literalPolyJetIncludePTerm31 i i N 0
        (principalScalarReduction31 (M.reducedP i i) (_root_.Polynomial.X ^ N) 0 (punit k T)) =
      principalScalarReduction31 (M.fullP i i) (_root_.Polynomial.X ^ N) 0 (punit k ∅) :=
  (M.literalPolyJetIncludePTerm_mk31 i i N 0 (punit k T)).trans
    (M.literalPolyJetIncluded_unit_rep31 i N)

theorem literalPolyJetIncluded_product31 (M : Omission T b) (i j l : Bool) (N : ℕ)
    {p q n : ℤ} (e : p + q = n)
    (x : principalScalarTerm31 (M.reducedP j l) (_root_.Polynomial.X ^ N) p)
    (y : principalScalarTerm31 (M.reducedP i j) (_root_.Polynomial.X ^ N) q) :
    M.literalPolyJetIncludePTerm31 i l N n
        (M.literalPolyJetPMul31 T (Finset.Subset.refl T) i j l N e x y) =
      M.literalPolyJetPMul31 (∅ : Finset I) (Finset.empty_subset T) i j l N e
        (M.literalPolyJetIncludePTerm31 j l N p x) (M.literalPolyJetIncludePTerm31 i j N q y) := by
  obtain ⟨x₀, hx⟩ :=
    (principalScalarSub31 (M.reducedP j l) (_root_.Polynomial.X ^ N) p).mkQ_surjective x
  obtain ⟨y₀, hy⟩ :=
    (principalScalarSub31 (M.reducedP i j) (_root_.Polynomial.X ^ N) q).mkQ_surjective y
  change principalScalarReduction31 (M.reducedP j l) (_root_.Polynomial.X ^ N) p x₀ = x at hx
  change principalScalarReduction31 (M.reducedP i j) (_root_.Polynomial.X ^ N) q y₀ = y at hy
  rw [← hx, ← hy]
  simpa only [M.literalPolyJetIncludePTerm_mk31, M.literalPolyJetPMul_mk31] using
    M.literalPolyJetIncluded_product_rep31 i j l N e x₀ y₀

#print axioms literalPolyJetIncludePTerm_mk31
#print axioms literalPolyJetIncluded_unit31
#print axioms literalPolyJetIncluded_product31
end HigherReconstruction.Characteristic.K.Axis.Omission
