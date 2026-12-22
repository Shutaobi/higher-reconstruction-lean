import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarGradedMul21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarDifferentialDegree21

/-! The degree-zero unit, both graded unit laws, associativity, and the
closed-unit equation read on the same normalized quotient. These do not
use the bundled cochain constructor or the parity/Leibniz comparison. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J) {m : Ops k (Sigma J)}

def normalizedCobGradedUnit21 (k : Type) [Field k] (u : Sigma J) :
    ↥(normalizedCobIntegralPiece21 k u 0) :=
  ⟨1,normalizedCobIntegralPiece_one21 u⟩

theorem normalizedCobGradedUnit_read21 : (normalizedCobGradedUnit21 k u).val = 1 := rfl

theorem normalizedCobGradedMul_unit21 {p : ℤ} (x : normalizedCobIntegralPiece21 k u p) :
    normalizedCobGradedMul21 u (zero_add p) (normalizedCobGradedUnit21 k u) x = x ∧
    normalizedCobGradedMul21 u (add_zero p) x (normalizedCobGradedUnit21 k u) = x := by
  constructor
  · apply Subtype.ext
    rw [normalizedCobGradedMul_read21,normalizedCobGradedUnit_read21,one_mul]
  · apply Subtype.ext
    rw [normalizedCobGradedMul_read21,normalizedCobGradedUnit_read21,mul_one]

theorem normalizedCobGradedMul_assoc21 {p q r n t : ℤ}
    (e : p+q=n) (d : n+r=t) (x : normalizedCobIntegralPiece21 k u p)
    (y : normalizedCobIntegralPiece21 k u q) (z : normalizedCobIntegralPiece21 k u r) :
    normalizedCobGradedMul21 u d (normalizedCobGradedMul21 u e x y) z =
      normalizedCobGradedMul21 u (show p+(q+r)=t by omega)
        x (normalizedCobGradedMul21 u (show q+r=q+r from rfl) y z) := by
  apply Subtype.ext
  simp only [normalizedCobGradedMul_read21,mul_assoc]

theorem normalizedCobGradedDifferential_unit21 (st : StrictMinimal (susp J) u m) :
    normalizedCobGradedDifferential21 u st 0 (normalizedCobGradedUnit21 k u) = 0 := by
  apply Subtype.ext
  calc
    (normalizedCobGradedDifferential21 u st 0 (normalizedCobGradedUnit21 k u)).val =
      normalizedCobDifferential21 u st (normalizedCobGradedUnit21 k u).val :=
      normalizedCobGradedDifferential_read21 u st 0 (normalizedCobGradedUnit21 k u)
    _ = normalizedCobDifferential21 u st (1 : NormalizedBlockAlgebra21 k u) :=
      congrArg (fun a : NormalizedBlockAlgebra21 k u => normalizedCobDifferential21 u st a)
        (normalizedCobGradedUnit_read21 (k:=k) u)
    _ = 0 := normalizedCobDifferential_atOne21 u st

#print axioms normalizedCobGradedUnit_read21
#print axioms normalizedCobGradedMul_unit21
#print axioms normalizedCobGradedMul_assoc21
#print axioms normalizedCobGradedDifferential_unit21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
