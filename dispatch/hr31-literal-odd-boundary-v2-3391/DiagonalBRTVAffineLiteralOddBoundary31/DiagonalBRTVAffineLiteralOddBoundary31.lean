import HigherReconstruction.DiagonalBRTVLiteralParityGlue31
import HigherReconstruction.DiagonalBRTVEntryFormula
import HigherReconstruction.DiagonalBRTVMatrixArrow

/-! The two genuine contracting components of an original finite
factorization give a degree −1 morphism in that *same* literal
matrix dg model. Its differential is the actual identity, not just
an unspecified zero object in a replacement homotopy category. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open DiagonalWeights
universe u v
variable {k : Type u} [Field k] {B : Type v} [CommRing B] {f : B}
variable (φ : k →+* B) {Q : Label f}
set_option maxRecDepth 4300

def epLiteralParityOddHom31
    (h₀ : Q.down.size.part B 0 →ₗ[B] Q.down.size.part B (-1))
    (h₁ : Q.down.size.part B (-1) →ₗ[B] Q.down.size.part B 0) :
    ((literal φ f).dg.hom Q Q).X (-1) :=
  glueParityMatrixHom31 h₀ h₁ (-1) (by decide) (by decide)

theorem epLiteralParityOddMatrix_identity31
    (h₀ : Q.down.size.part B 0 →ₗ[B] Q.down.size.part B (-1))
    (h₁ : Q.down.size.part B (-1) →ₗ[B] Q.down.size.part B 0)
    (e₀ : Q.down.d₁.comp h₀ + h₁.comp Q.down.d₀ = LinearMap.id)
    (e₁ : Q.down.d₀.comp h₁ + h₀.comp Q.down.d₁ = LinearMap.id)
    [DecidableEq Q.down.size.idx] :
    Q.down.D * glueParityMatrix31 h₀ h₁ + glueParityMatrix31 h₀ h₁ * Q.down.D = 1 := by
  let H := glueParityMatrix31 h₀ h₁
  let D := Q.down.D
  let L : (Q.down.size.idx → B) →ₗ[B] (Q.down.size.idx → B) :=
    D.mulVecLin.comp H.mulVecLin + H.mulVecLin.comp D.mulVecLin
  have he (x : Q.down.size.part B 0) : L x.val = x.val := by
    change D.mulVec (H.mulVec x.val) + H.mulVec (Q.down.d₀ x).val = x.val
    rw [show H.mulVec x.val = (h₀ x).val from
      (glueParityMatrix_eval31 h₀ h₁ x.val).trans (glueParityLinear_even31 h₀ h₁ x)]
    rw [show H.mulVec (Q.down.d₀ x).val = (h₁ (Q.down.d₀ x)).val from
      (glueParityMatrix_eval31 h₀ h₁ (Q.down.d₀ x).val).trans
        (glueParityLinear_odd31 h₀ h₁ (Q.down.d₀ x))]
    exact congrArg Subtype.val (LinearMap.congr_fun e₀ x)
  have ho (x : Q.down.size.part B (-1)) : L x.val = x.val := by
    change D.mulVec (H.mulVec x.val) + H.mulVec (Q.down.d₁ x).val = x.val
    rw [show H.mulVec x.val = (h₁ x).val from
      (glueParityMatrix_eval31 h₀ h₁ x.val).trans (glueParityLinear_odd31 h₀ h₁ x)]
    rw [show H.mulVec (Q.down.d₁ x).val = (h₀ (Q.down.d₁ x)).val from
      (glueParityMatrix_eval31 h₀ h₁ (Q.down.d₁ x).val).trans
        (glueParityLinear_even31 h₀ h₁ (Q.down.d₁ x))]
    exact congrArg Subtype.val (LinearMap.congr_fun e₁ x)
  have hL (x : Q.down.size.idx → B) : L x = x := by
    let x₀ := Q.down.size.partProject31 0 x
    let x₁ := Q.down.size.partProject31 (-1) x
    have hsum : x₀.val+x₁.val = x := Q.down.size.partProject_parity_sum31 x
    calc
      _ = L (x₀.val+x₁.val) := congrArg L hsum.symm
      _ = _ := by rw [map_add,he x₀,ho x₁,hsum]
  change D*H+H*D = 1
  apply Matrix.ext_of_mulVec_single
  intro i
  let x : Q.down.size.idx → B := Pi.single i (1:B)
  change (D*H+H*D).mulVec x = (1 : Matrix Q.down.size.idx Q.down.size.idx B).mulVec x
  rw [Matrix.add_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.one_mulVec]
  exact hL x

theorem epLiteralOddIdentity_boundary31
    (h₀ : Q.down.size.part B 0 →ₗ[B] Q.down.size.part B (-1))
    (h₁ : Q.down.size.part B (-1) →ₗ[B] Q.down.size.part B 0)
    (e₀ : Q.down.d₁.comp h₀ + h₁.comp Q.down.d₀ = LinearMap.id)
    (e₁ : Q.down.d₀.comp h₁ + h₀.comp Q.down.d₁ = LinearMap.id) :
    (show ((literal φ f).dg.hom Q Q).X 0 from
      ((literal φ f).dg.hom Q Q).d (-1) (epLiteralParityOddHom31 φ h₀ h₁)) =
        (literal φ f).dg.id Q := by
  classical
  apply Subtype.ext
  change raw φ (((literal φ f).dg.hom Q Q).d (-1) (epLiteralParityOddHom31 φ h₀ h₁)) =
    raw φ ((literal φ f).dg.id Q)
  rw [entry_d,entry_id,twist,if_neg (by decide),sub_neg_eq_add]
  exact epLiteralParityOddMatrix_identity31 (Q:=Q) h₀ h₁ e₀ e₁

#print axioms epLiteralParityOddMatrix_identity31
#print axioms epLiteralOddIdentity_boundary31
end HigherReconstruction.PointRecovery.Morita.Z2
end
