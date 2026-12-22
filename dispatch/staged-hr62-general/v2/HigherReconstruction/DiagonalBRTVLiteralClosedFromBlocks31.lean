import HigherReconstruction.DiagonalBRTVLiteralParityGlue31
import HigherReconstruction.DiagonalBRTVLiteralClosedCokerMap31

/-! Two actual compatible parity blocks give a closed map of the
original literal matrix table. Conjugation at the two parity blocks
suffices because they jointly span the whole carrier. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
universe u v
variable {k : Type u} [Field k] {B : Type v} [CommRing B] {f : B}
variable {Q T : Label f}
variable (e : Q.down.size.part B 0 →ₗ[B] T.down.size.part B 0)
variable (o : Q.down.size.part B (-1) →ₗ[B] T.down.size.part B (-1))
variable (h₁ : ∀ z, e (Q.down.d₁ z) = T.down.d₁ (o z))
variable (h₀ : ∀ z, o (Q.down.d₀ z) = T.down.d₀ (e z))
set_option maxHeartbeats 950000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

include h₁ h₀ in
theorem glueParityLinear_commutes31 (z : Q.down.size.idx → B) :
    T.down.D.mulVecLin (glueParityLinear31 e o z) =
      glueParityLinear31 e o (Q.down.D.mulVecLin z) := by
  let ze := Q.down.size.partProject31 0 z
  let zo := Q.down.size.partProject31 (-1) z
  have hs : ze.val+zo.val=z := Q.down.size.partProject_parity_sum31 z
  have ce : T.down.D.mulVecLin (glueParityLinear31 e o ze.val) =
      glueParityLinear31 e o (Q.down.D.mulVecLin ze.val) := by
    rw [glueParityLinear_even31]
    change (T.down.d₀ (e ze)).val = glueParityLinear31 e o (Q.down.d₀ ze).val
    rw [glueParityLinear_odd31,h₀]
  have co : T.down.D.mulVecLin (glueParityLinear31 e o zo.val) =
      glueParityLinear31 e o (Q.down.D.mulVecLin zo.val) := by
    rw [glueParityLinear_odd31]
    change (T.down.d₁ (o zo)).val = glueParityLinear31 e o (Q.down.d₁ zo).val
    rw [glueParityLinear_even31,h₁]
  calc
    _ = T.down.D.mulVecLin (glueParityLinear31 e o (ze.val+zo.val)) :=
      congrArg (fun v => T.down.D.mulVecLin (glueParityLinear31 e o v)) hs.symm
    _ = glueParityLinear31 e o (Q.down.D.mulVecLin (ze.val+zo.val)) := by
      rw [map_add (glueParityLinear31 e o),map_add T.down.D.mulVecLin,map_add Q.down.D.mulVecLin,
        map_add (glueParityLinear31 e o),ce,co]
    _ = _ := congrArg (fun v => glueParityLinear31 e o (Q.down.D.mulVecLin v)) hs

include h₁ h₀ in
theorem glueParityMatrix_commutes31 :
    T.down.D * glueParityMatrix31 e o = glueParityMatrix31 e o * Q.down.D := by
  classical
  apply Matrix.toLin'.injective
  have hG : Matrix.toLin' (glueParityMatrix31 e o) = glueParityLinear31 e o :=
    LinearMap.ext (glueParityMatrix_eval31 e o)
  rw [Matrix.toLin'_mul,Matrix.toLin'_mul,hG]
  exact LinearMap.ext (glueParityLinear_commutes31 e o h₁ h₀)

variable (φ : k →+* B)

include h₁ h₀ in
def literalClosedFromBlocks31 : (literal φ f).dg.ZMap Q T 0 := by
  let x : ((literal φ f).dg.hom Q T).X 0 := glueParityMatrixHom31 e o 0 rfl (by decide)
  refine ⟨x,?_⟩
  apply Subtype.ext
  change raw φ (((literal φ f).dg.hom Q T).d 0 x) = 0
  rw [entry_d]
  change T.down.D * glueParityMatrix31 e o - glueParityMatrix31 e o * Q.down.D = 0
  exact sub_eq_zero.mpr (glueParityMatrix_commutes31 e o h₁ h₀)

theorem literalClosedFromBlocks_even31 (z : Q.down.size.part B 0) :
    literalZeroBlock31 φ (literalClosedFromBlocks31 e o h₁ h₀ φ).val 0 z = e z := by
  apply Subtype.ext
  change (glueParityMatrix31 e o).mulVec z.val = (e z).val
  rw [glueParityMatrix_eval31,glueParityLinear_even31]

theorem literalClosedFromBlocks_odd31 (z : Q.down.size.part B (-1)) :
    literalZeroBlock31 φ (literalClosedFromBlocks31 e o h₁ h₀ φ).val (-1) z = o z := by
  apply Subtype.ext
  change (glueParityMatrix31 e o).mulVec z.val = (o z).val
  rw [glueParityMatrix_eval31,glueParityLinear_odd31]

#print axioms glueParityLinear_commutes31
#print axioms glueParityMatrix_commutes31
#print axioms literalClosedFromBlocks31
#print axioms literalClosedFromBlocks_even31
#print axioms literalClosedFromBlocks_odd31
end HigherReconstruction.PointRecovery.Morita.Z2
end
