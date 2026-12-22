import HigherReconstruction.DiagonalBRTVLiteralStandardBlockCone31

/-! Scalar null-homotopies on the same literal signed block cone.
No support theorem, base-change comparison or quasi-isomorphism is used. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
universe u
variable {A : Type u} [CommRing A]
variable {X Y : Type} [Fintype X] [Fintype Y]

private theorem literalConeScalarHomotopy_off21
    [DecidableEq X] [DecidableEq Y] (a b : A)
    (Dx Hx : Matrix X X A) (Dy Hy : Matrix Y Y A) (f : Matrix Y X A)
    (hX : Dx * Hx + Hx * Dx = a • (1 : Matrix X X A))
    (hY : Dy * Hy + Hy * Dy = b • (1 : Matrix Y Y A))
    (hf : Dy * f = f * Dx) :
    (Dy * (Hy * f * Hx) + f * (-(b • Hx))) +
      ((a • Hy) * f + (Hy * f * Hx) * (-Dx)) = 0 := by
  have y : Dy * (Hy * f * Hx) + Hy * (Dy * (f * Hx)) = f * (b • Hx) := by
    calc
      _ = (Dy * Hy + Hy * Dy) * (f * Hx) := by
        rw [Matrix.add_mul]
        simp only [Matrix.mul_assoc]
      _ = _ := by simp only [hY,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul]
  have x : Hy * (Dy * (f * Hx)) + (Hy * f * Hx) * Dx = (a • Hy) * f := by
    have eq : Dy * (f * Hx) = f * (Dx * Hx) := by
      rw [← Matrix.mul_assoc,hf,Matrix.mul_assoc]
    calc
      _ = Hy * (f * (Dx * Hx + Hx * Dx)) := by
        rw [eq,Matrix.mul_add,Matrix.mul_add]
        simp only [Matrix.mul_assoc]
      _ = _ := by simp only [hX,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]
  rw [Matrix.mul_neg,Matrix.mul_neg,← y,← x]
  abel

def literalConeScalarHomotopyBlock21 (a b : A)
    (Hx : Matrix X X A) (Hy : Matrix Y Y A) (f : Matrix Y X A) :
    Matrix (Y ⊕ X) (Y ⊕ X) A :=
  Matrix.fromBlocks (a • Hy) (Hy * f * Hx) 0 (-(b • Hx))

theorem literalConeScalarHomotopyBlock_equation21
    [DecidableEq X] [DecidableEq Y] (a b : A)
    (Dx Hx : Matrix X X A) (Dy Hy : Matrix Y Y A) (f : Matrix Y X A)
    (hX : Dx * Hx + Hx * Dx = a • (1 : Matrix X X A))
    (hY : Dy * Hy + Hy * Dy = b • (1 : Matrix Y Y A))
    (hf : Dy * f = f * Dx) :
    let D := Matrix.fromBlocks Dy f (0 : Matrix X Y A) (-Dx)
    let H := literalConeScalarHomotopyBlock21 a b Hx Hy f
    D * H + H * D = (a * b) • (1 : Matrix (Y ⊕ X) (Y ⊕ X) A) := by
  dsimp only [literalConeScalarHomotopyBlock21]
  have hdY : Dy * (a • Hy) + (a • Hy) * Dy = (a*b) • (1 : Matrix Y Y A) := by
    rw [Matrix.mul_smul,Matrix.smul_mul,← smul_add,hY,smul_smul]
  have hdX : (-Dx) * (-(b • Hx)) + (-(b • Hx)) * (-Dx) =
      (a*b) • (1 : Matrix X X A) := by
    simp only [Matrix.neg_mul,Matrix.mul_neg,neg_neg,Matrix.mul_smul,Matrix.smul_mul,
      ← smul_add,hX,smul_smul,mul_comm b a]
  have off := literalConeScalarHomotopy_off21 a b Dx Hx Dy Hy f hX hY hf
  rw [Matrix.fromBlocks_multiply,Matrix.fromBlocks_multiply,← Matrix.fromBlocks_one,
    Matrix.fromBlocks_smul]
  simp only [Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add]
  apply Matrix.ext
  rintro (i|i) (j|j)
  · exact congrArg (fun M : Matrix Y Y A => M i j) hdY
  · exact congrArg (fun M : Matrix Y X A => M i j) off
  · exact zero_add (0:A)
  · exact congrArg (fun M : Matrix X X A => M i j) hdX

open scoped Classical in
theorem literalStandardCone_scalarHomotopyRaw21 {F : A} (Q T : Factor A F)
    (f : Matrix T.size.idx Q.size.idx A) (closed : T.D * f = f * Q.D)
    (a b : A) (Hx : Matrix Q.size.idx Q.size.idx A) (Hy : Matrix T.size.idx T.size.idx A)
    (hX : Q.D * Hx + Hx * Q.D = a • (1 : Matrix Q.size.idx Q.size.idx A))
    (hY : T.D * Hy + Hy * T.D = b • (1 : Matrix T.size.idx T.size.idx A)) :
    let H := literalConeScalarHomotopyBlock21 a b Hx Hy f
    Factor.literalConeMatrix31 Q T f * H + H * Factor.literalConeMatrix31 Q T f =
      (a * b) • (1 : Matrix (T.size.idx ⊕ Q.size.idx) (T.size.idx ⊕ Q.size.idx) A) :=
  literalConeScalarHomotopyBlock_equation21 a b Q.D Hx T.D Hy f hX hY closed

#print axioms literalConeScalarHomotopyBlock21
#print axioms literalConeScalarHomotopyBlock_equation21
#print axioms literalStandardCone_scalarHomotopyRaw21
end HigherReconstruction.PointRecovery.Morita.Z2
end
