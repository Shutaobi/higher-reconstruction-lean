import HigherReconstruction.DiagonalDGARealization
import HigherReconstruction.DiagonalTensorDGA

/-!
# Absolute Hochschild cohomology calculated by the completed diagonal

B is the ordinary Eisenbud endomorphism algebra over k, A its actual
absolute enveloping dg algebra, L the completed mixed endomorphism
algebra. The k-linear unital product comparison is composed from two
maps fixed on complexes, not a product transported by definition.

Named external inputs:
* thick-generator dg Yoneda and derived Hom of a telescope;
* ordinary field Künneth and change of dg algebras along a qiso.
K-injective replacements are arbitrary explicit data at both steps.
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

abbrev regularL : ModuleR (completedAlgebra hb).source := asL hb

abbrev HH (W : Resolution (diagonalModule hb)) (n : ℤ) := H (maps W.J W.J) n

variable (R : Resolution (regularL hb)) (U : Resolution ((dgAlpha hb).res R.J))

def hochschildResolution : Resolution (diagonalModule hb) := (dgAlpha hb).resolved R U

theorem change_quasi (h : Nonlinear (embedPotential F)) (κ : FieldKunneth.{u,max u v} k)
    (extR : RHomRestriction.{u,max u v,max u v} (constantMap k I)) :
    Quasi ((dgAlpha hb).derived R.J U) :=
  extR _ (dgAlpha_quasi hb h κ) _ R.J R.localizes U

structure AbsoluteResult where
  equiv : ∀ n, H (endComplex (embedPotential F)) n ≃+ HH hb (hochschildResolution hb R U) n
  via : Multiplicative (embed_split hb) (resolved hb R)
  square : ∀ n x, onH (out U) n (equiv n x) = onH ((dgAlpha hb).derived R.J U) n
    (reduceH (constantMap k I) (maps R.J R.J) n (via.equiv n x))
  linear : ∀ n c x, equiv n (constantMap k I c • x) = c • equiv n x
  unit : equiv 0 (identityClass (embedPotential F)) = idClass U.J
  mul : ∀ {n m : ℤ} (x : H (endComplex (embedPotential F)) n) (y : H (endComplex (embedPotential F)) m),
    equiv (n+m) (endMult x y) = mult (equiv n x) (equiv m y)

set_option maxHeartbeats 640000 in
def throughAbsolute [DecidableEq I] (h : Nonlinear (embedPotential F))
    (extY : ThickYoneda (DiagonalComparison.point (embed_split hb)))
    (extH : RHomHocolim (L (embed_split hb))) (κ : FieldKunneth.{u,max u v} k)
    (extR : RHomRestriction.{u,max u v,max u v} (constantMap k I)) :
    AbsoluteResult hb R U := by
  let a := through_B hb R h extY extH
  let q := change_quasi hb R U h κ extR
  let f := (dgAlpha hb).restriction U q
  exact {
    equiv n := (a.equiv n).toAddEquiv.trans (f n)
    via := a
    square n x := (dgAlpha hb).restriction_square U q (a.equiv n x)
    linear n c x := by
      change f n (a.equiv n (constantMap k I c • x)) = c • f n (a.equiv n x)
      rw [map_smul]
      exact (dgAlpha hb).restriction_smul U q c (a.equiv n x)
    unit := by
      change f 0 (a.equiv 0 (identityClass _)) = _
      rw [a.unit]
      exact (dgAlpha hb).restriction_one U q
    mul := by
      intro n m x y
      change f (n+m) (a.equiv (n+m) (endMult x y)) = _
      rw [a.mul]
      exact (dgAlpha hb).restriction_mul U q (a.equiv n x) (a.equiv m y) }

#print axioms hochschildResolution
#print axioms change_quasi
#print axioms throughAbsolute
#check throughAbsolute
end
end HigherReconstruction.DiagonalOrdinary
