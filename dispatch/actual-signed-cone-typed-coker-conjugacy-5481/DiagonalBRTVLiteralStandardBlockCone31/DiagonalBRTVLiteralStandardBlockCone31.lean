import HigherReconstruction.DiagonalBRTVMatrixArrow
import HigherReconstruction.DiagonalBRTVFiniteMF

/-! The genuine literal matrix-factorization cone of the same even
closed matrix: the original target and the parity-flipped original
source, with the given map in the upper off-diagonal block. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2.Factor
universe u
variable {A : Type u} [CommRing A] {f : A} (Q T : Factor A f)

def literalConeShape31 : Shape where
  idx := T.size.idx ⊕ Q.size.idx
  w := Sum.elim T.size.w (fun a => Q.size.w a+1)

def literalConeMatrix31 (g : Matrix T.size.idx Q.size.idx A) :
    Matrix (literalConeShape31 Q T).idx (literalConeShape31 Q T).idx A :=
  Matrix.fromBlocks T.D g 0 (-Q.D)

theorem literalConeMatrix_odd31 (g : Matrix T.size.idx Q.size.idx A)
    (hg : g ∈ Q.size.entries T.size A 0) :
    literalConeMatrix31 Q T g ∈ (literalConeShape31 Q T).entries (literalConeShape31 Q T) A 1 := by
  apply ((literalConeShape31 Q T).parity (literalConeShape31 Q T) A _ 1).mpr
  rintro (a|a) (b|b) h
  · exact (T.size.parity T.size A T.D 1).mp T.odd a b h
  · exact (Q.size.parity T.size A g 0).mp hg a b (by
      change (1+T.size.w a)%2 ≠ (Q.size.w b+1)%2 at h
      omega)
  · rfl
  · change -Q.D a b=0
    rw [(Q.size.parity Q.size A Q.D 1).mp Q.odd a b (by
      change (1+(Q.size.w a+1))%2 ≠ (Q.size.w b+1)%2 at h
      omega),neg_zero]

open scoped Classical in
theorem literalConeMatrix_square31 (g : Matrix T.size.idx Q.size.idx A) (hg : T.D*g=g*Q.D) :
    literalConeMatrix31 Q T g * literalConeMatrix31 Q T g =
      f • (1 : Matrix (literalConeShape31 Q T).idx (literalConeShape31 Q T).idx A) := by
  have h₀ : Matrix.fromBlocks T.D g 0 (-Q.D) * Matrix.fromBlocks T.D g 0 (-Q.D) =
      f • (1 : Matrix (T.size.idx ⊕ Q.size.idx) (T.size.idx ⊕ Q.size.idx) A) := by
    rw [Matrix.fromBlocks_multiply,← Matrix.fromBlocks_one,Matrix.fromBlocks_smul]
    simp [Matrix.mul_neg,Matrix.neg_mul,hg,T.square,Q.square]
  refine h₀.trans ?_
  congr 1
  have one_irrel (d e : DecidableEq (T.size.idx ⊕ Q.size.idx)) :
      (letI := d; (1 : Matrix (T.size.idx ⊕ Q.size.idx) (T.size.idx ⊕ Q.size.idx) A)) =
      (letI := e; (1 : Matrix (T.size.idx ⊕ Q.size.idx) (T.size.idx ⊕ Q.size.idx) A)) := by
    rw [Subsingleton.elim d e]
  exact one_irrel _ _

def literalConeFactor31 (g : Matrix T.size.idx Q.size.idx A)
    (h : g ∈ Q.size.entries T.size A 0) (hg : T.D*g=g*Q.D) : Factor A f := by
  classical
  exact ⟨literalConeShape31 Q T,literalConeMatrix31 Q T g,literalConeMatrix_odd31 Q T g h,
    literalConeMatrix_square31 Q T g hg⟩

#print axioms literalConeMatrix_odd31
#print axioms literalConeMatrix_square31
#print axioms literalConeFactor31
end HigherReconstruction.PointRecovery.Morita.Z2.Factor
end
