import HigherReconstruction.DiagonalBRTVLiteralCoefficientEnd21
import HigherReconstruction.DiagonalTargetPoint
import HigherReconstruction.HHBarCharHExtCorrect

/-! Coefficient change at the literal folded closed-point factorization.
The ordered word read is on the original matrix frame. Matching that
coefficient-changed frame to an independently constructed target fold
is recorded separately and is not used to assume a quasi-isomorphism. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian DiagonalMixed PointRecovery PointRecovery.Morita
open DiagonalClasses (cls onCycles onH)
open scoped Classical
universe u
variable {k l I : Type u} [Field k] [Field l] [Fintype I]
variable {F : P k I} {b : I → P k I} (hb : Splits F b)
variable (g : P k I →+* P l I)
local notation "φ₀" => algebraMap k (P k I)
local notation "T₀" => (Z2.literal (algebraMap k (P k I)) F).dg
local notation "T₁" => (Z2.literal (g.comp (algebraMap k (P k I))) (g F)).dg

abbrev literalKoszulPointLabel21 : Z2.Label F :=
  ULift.up (Z2.fold (PointRecovery.point hb))

abbrev literalKoszulCoefficientPointLabel21 : Z2.Label (g F) :=
  Z2.coefficientLabel21 g (literalKoszulPointLabel21 hb)

/-- Exact target-fold normalization. A later application must establish
this on its actual chosen field-extended factorization. -/
def LiteralKoszulCoefficientPointSetup21 {b' : I → P l I} (hb' : Splits (g F) b') : Prop :=
  literalKoszulCoefficientPointLabel21 hb g = literalKoszulPointLabel21 hb'

abbrev literalKoszulCoefficientChain21 :=
  Z2.literalCoefficientChain21 g (algebraMap k (P k I))
    (literalKoszulPointLabel21 hb) (literalKoszulPointLabel21 hb)

theorem literalKoszulCoefficientOrderedClass21 (n : ℤ)
    (x : (T₀).ZMap (literalKoszulPointLabel21 hb) (literalKoszulPointLabel21 hb) n)
    (w : List (Matrix (literalKoszulPointLabel21 hb).down.size.idx
      (literalKoszulPointLabel21 hb).down.size.idx (P k I)))
    (read : Z2.raw (algebraMap k (P k I)) x.val = w.prod) :
    let y := onCycles (literalKoszulCoefficientChain21 hb g) n x
    (onH (literalKoszulCoefficientChain21 hb g) n
      (cls ((T₀).hom (literalKoszulPointLabel21 hb) (literalKoszulPointLabel21 hb)) n x) =
      cls ((T₁).hom (literalKoszulCoefficientPointLabel21 hb g)
        (literalKoszulCoefficientPointLabel21 hb g)) n y) ∧
    Z2.raw (g.comp (algebraMap k (P k I))) y.val =
      (w.map (Z2.coefficientMatrix21 g)).prod :=
  ⟨Z2.literalCoefficientClass_read21 g (algebraMap k (P k I)) n x,
    Z2.literalCoefficientCycle_orderedRaw21 g (algebraMap k (P k I)) n x w read⟩

#print axioms literalKoszulPointLabel21
#print axioms LiteralKoszulCoefficientPointSetup21
#print axioms literalKoszulCoefficientOrderedClass21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
