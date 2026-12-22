import HigherReconstruction.DiagonalGradedProduct
import HigherReconstruction.DiagonalAbsoluteRHom

/-!
# §2.2, absolute graded Hochschild algebra of the stabilized point

The left hand cohomology is represented on the actual algebraic
Koszul exterior algebra over power series and Laurent polynomials.
The right hand cohomology is computed on an explicit K-injective
resolution over the algebraic enveloping dg algebra (periods independent).
The comparison preserves the literal unit and products and specifies
its value on every Koszul cycle. No bracket or derived-locality claim.
-/
namespace HigherReconstruction.DiagonalOrdinary
noncomputable section
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar
open scoped Classical
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I]
open DiagonalTower DiagonalRight DiagonalPhi
open DiagonalTensor
open DiagonalDGA DiagonalEnriched DiagonalComparison DiagonalClasses DiagonalEnd DiagonalResidue
variable [CharZero k] {F : P k I} {b : I → P k I} (hb : Splits F b)
open DiagonalForms
variable (R : Resolution (regularL hb)) (U : Resolution ((dgAlpha hb).res R.J))
variable [DecidableEq I]

structure KoszulResult where
  equiv : ∀ n, KH F n ≃+ HH hb (hochschildResolution hb R U) n
  via : AbsoluteResult hb R U
  linear : ∀ n c x, equiv n (constantMap k I c • x) = c • equiv n x
  one : equiv 0 (DiagonalForms.unit F) = idClass U.J
  product : ∀ {n m : ℤ} (x : KH F n) (y : KH F m),
    equiv (n+m) (exterior F x y) = mult (equiv n x) (equiv m y)
  formula : ∀ {n : ℤ} (x : cycles (complex F) n),
    equiv n (cls (complex F) n x) = via.equiv n (cls (endComplex (embedPotential F)) n (lifted F x))

def absoluteKoszul (h : Nonlinear (embedPotential F))
    (extY : ThickYoneda (DiagonalComparison.point (embed_split hb)))
    (extH : RHomHocolim (L (embed_split hb))) (κ : FieldKunneth.{u,max u v} k)
    (extR : RHomRestriction.{u,max u v,max u v} (constantMap k I)) :
    KoszulResult hb R U := by
  let a := throughAbsolute hb R U h extY extH κ extR
  exact {
    equiv n := (toEnd F n).toAddEquiv.trans (a.equiv n)
    via := a
    linear n c x := by
      change a.equiv n (toEnd F n (constantMap k I c • x)) = c • a.equiv n (toEnd F n x)
      rw [map_smul,a.linear]
    one := by
      change a.equiv 0 (toEnd F 0 (DiagonalForms.unit F)) = _
      rw [toEnd_one,a.unit]
    product := by
      intro n m x y
      change a.equiv (n+m) (toEnd F (n+m) (exterior F x y)) = _
      rw [toEnd_mul,a.mul]
      rfl
    formula := by
      intro n x
      change a.equiv n (toEnd F n (cls (complex F) n x)) = _
      rw [toEnd_cls] }

#print axioms absoluteKoszul
#check absoluteKoszul
end
end HigherReconstruction.DiagonalOrdinary
