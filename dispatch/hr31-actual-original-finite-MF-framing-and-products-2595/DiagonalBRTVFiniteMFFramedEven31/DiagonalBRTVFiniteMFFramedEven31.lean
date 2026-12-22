import HigherReconstruction.DiagonalBRTVFiniteMF

/-! Strict even arrows in two actual finite-projective factorizations,
expressed in any chosen finite bases of their parity modules. -/

noncomputable section
open scoped Classical

namespace HigherReconstruction.PointRecovery.Morita.Z2.FiniteMF

universe v
variable {A : Type v} [CommRing A] {f : A}
variable {Q T V : FiniteMF A f}
variable {B C B' C' B'' C'' : Type}
variable [Fintype B] [Fintype C] [Fintype B'] [Fintype C'] [Fintype B''] [Fintype C'']
variable (b : Module.Basis B A Q.E) (c : Module.Basis C A Q.O)
variable (b' : Module.Basis B' A T.E) (c' : Module.Basis C' A T.O)
variable (b'' : Module.Basis B'' A V.E) (c'' : Module.Basis C'' A V.O)

/-- The original finite rectangular matrix of the two parity maps. -/
def framedEvenMatrix31 (x : Q.E →ₗ[A] T.E) (y : Q.O →ₗ[A] T.O) :
    Matrix (B' ⊕ C') (B ⊕ C) A :=
  Matrix.fromBlocks (LinearMap.toMatrix b b' x) 0 0 (LinearMap.toMatrix c c' y)

theorem framedEvenMatrix_grade31 (x : Q.E →ₗ[A] T.E) (y : Q.O →ₗ[A] T.O) :
    framedEvenMatrix31 b c b' c' x y ∈ (basisShape B C).entries (basisShape B' C') A 0 := by
  rintro (i|i) (j|j) h
  · exact (h (by decide)).elim
  · rfl
  · rfl
  · exact (h (by decide)).elim

theorem framedEvenMatrix_comm31 (x : Q.E →ₗ[A] T.E) (y : Q.O →ₗ[A] T.O)
    (h₀ : T.d₀.comp x = y.comp Q.d₀) (h₁ : T.d₁.comp y = x.comp Q.d₁) :
    (T.framed b' c').D * framedEvenMatrix31 b c b' c' x y =
      framedEvenMatrix31 b c b' c' x y * (Q.framed b c).D := by
  change T.blocks b' c' * framedEvenMatrix31 b c b' c' x y =
    framedEvenMatrix31 b c b' c' x y * Q.blocks b c
  simp only [blocks,framedEvenMatrix31,Matrix.fromBlocks_multiply,Matrix.zero_mul,
    Matrix.mul_zero,zero_add,add_zero,← LinearMap.toMatrix_comp c c' b',
    ← LinearMap.toMatrix_comp b b' c',← LinearMap.toMatrix_comp c b b',
    ← LinearMap.toMatrix_comp b c c',h₀,h₁]

theorem framedEvenMatrix_id31 :
    framedEvenMatrix31 b c b c LinearMap.id LinearMap.id =
      (1 : Matrix (B ⊕ C) (B ⊕ C) A) := by
  rw [framedEvenMatrix31,LinearMap.toMatrix_id,LinearMap.toMatrix_id,Matrix.fromBlocks_one]

theorem framedEvenMatrix_comp31 (x : Q.E →ₗ[A] T.E) (y : Q.O →ₗ[A] T.O)
    (z : T.E →ₗ[A] V.E) (w : T.O →ₗ[A] V.O) :
    framedEvenMatrix31 b c b'' c'' (z.comp x) (w.comp y) =
      framedEvenMatrix31 b' c' b'' c'' z w * framedEvenMatrix31 b c b' c' x y := by
  simp only [framedEvenMatrix31,Matrix.fromBlocks_multiply,Matrix.zero_mul,
    Matrix.mul_zero,zero_add,add_zero,← LinearMap.toMatrix_comp b b' b'',
    ← LinearMap.toMatrix_comp c c' c'']

#print axioms framedEvenMatrix_grade31
#print axioms framedEvenMatrix_comm31
#print axioms framedEvenMatrix_id31
#print axioms framedEvenMatrix_comp31
end HigherReconstruction.PointRecovery.Morita.Z2.FiniteMF
end
