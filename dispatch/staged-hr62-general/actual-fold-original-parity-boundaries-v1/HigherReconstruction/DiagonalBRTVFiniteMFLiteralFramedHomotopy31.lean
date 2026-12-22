import HigherReconstruction.DiagonalBRTVFiniteMFLiteralFramedProducts31

/-! Actual odd homotopies in the same finite frames.  Their differential
is the original literal degree-zero anticommutator, with its sign fixed. -/

noncomputable section
open scoped Classical
namespace HigherReconstruction.PointRecovery.Morita.Z2.FiniteMF
open FormalDiagonalHessian DiagonalWeights
universe u v
set_option maxRecDepth 4200

section Block
variable {A : Type v} [CommRing A] {f : A} {Q T : FiniteMF A f}
variable {B C B' C' : Type} [Fintype B] [Fintype C] [Fintype B'] [Fintype C']
variable (b : Module.Basis B A Q.E) (c : Module.Basis C A Q.O)
variable (b' : Module.Basis B' A T.E) (c' : Module.Basis C' A T.O)

def framedOddMatrix31 (x : Q.E →ₗ[A] T.O) (y : Q.O →ₗ[A] T.E) :
    Matrix (B' ⊕ C') (B ⊕ C) A :=
  Matrix.fromBlocks 0 (LinearMap.toMatrix c b' y) (LinearMap.toMatrix b c' x) 0

theorem framedOddMatrix_grade31 (x : Q.E →ₗ[A] T.O) (y : Q.O →ₗ[A] T.E) :
    framedOddMatrix31 b c b' c' x y ∈ (basisShape B C).entries (basisShape B' C') A (-1) := by
  rintro (i|i) (j|j) h
  · rfl
  · exact (h (by decide)).elim
  · exact (h (by decide)).elim
  · rfl

theorem framedOddMatrix_boundary31 (x : Q.E →ₗ[A] T.O) (y : Q.O →ₗ[A] T.E) :
    (T.framed b' c').D * framedOddMatrix31 b c b' c' x y +
      framedOddMatrix31 b c b' c' x y * (Q.framed b c).D =
        framedEvenMatrix31 b c b' c' (T.d₁.comp x + y.comp Q.d₀) (T.d₀.comp y + x.comp Q.d₁) := by
  change T.blocks b' c' * framedOddMatrix31 b c b' c' x y +
      framedOddMatrix31 b c b' c' x y * Q.blocks b c = _
  simp only [blocks,framedOddMatrix31,framedEvenMatrix31,Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_add,Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,
    ← LinearMap.toMatrix_comp b c' b',← LinearMap.toMatrix_comp c b' c',
    ← LinearMap.toMatrix_comp b c b',← LinearMap.toMatrix_comp c b c',map_add]
end Block

variable {k I : Type u} [Field k] [Fintype I] {F : P k I}
variable {Q T : FiniteMF (P k I) F}

def framedPowerSeriesOddRow31 (x : Q.E →ₗ[P k I] T.O) (y : Q.O →ₗ[P k I] T.E) :
    ((Z2.literal (algebraMap k (P k I)) F).dg.hom
      (framedPowerSeriesLabel31 Q) (framedPowerSeriesLabel31 T)).X (-1) :=
  ⟨framedOddMatrix31 (powerEvenBasis31 Q) (powerOddBasis31 Q)
      (powerEvenBasis31 T) (powerOddBasis31 T) x y,
    framedOddMatrix_grade31 (powerEvenBasis31 Q) (powerOddBasis31 Q)
      (powerEvenBasis31 T) (powerOddBasis31 T) x y⟩

theorem framedPowerSeriesOddRow_d31 (x : Q.E →ₗ[P k I] T.O) (y : Q.O →ₗ[P k I] T.E) :
    ((Z2.literal (algebraMap k (P k I)) F).dg.hom
      (framedPowerSeriesLabel31 Q) (framedPowerSeriesLabel31 T)).d (-1)
        (framedPowerSeriesOddRow31 x y) =
          framedPowerSeriesRow31 (T.d₁.comp x + y.comp Q.d₀) (T.d₀.comp y + x.comp Q.d₁) := by
  apply Subtype.ext
  change Z2.raw (algebraMap k (P k I))
    (((Z2.literal (algebraMap k (P k I)) F).dg.hom
      (framedPowerSeriesLabel31 Q) (framedPowerSeriesLabel31 T)).d (-1)
        (framedPowerSeriesOddRow31 x y)) =
    Z2.raw (algebraMap k (P k I))
      (framedPowerSeriesRow31 (T.d₁.comp x + y.comp Q.d₀) (T.d₀.comp y + x.comp Q.d₁))
  rw [Z2.entry_d,twist,if_neg (by decide),sub_neg_eq_add]
  exact framedOddMatrix_boundary31 (powerEvenBasis31 Q) (powerOddBasis31 Q)
    (powerEvenBasis31 T) (powerOddBasis31 T) x y

theorem framedPowerSeriesRow_sub31 (x z : Q.E →ₗ[P k I] T.E) (y w : Q.O →ₗ[P k I] T.O) :
    framedPowerSeriesRow31 (x-z) (y-w) =
      framedPowerSeriesRow31 x y-framedPowerSeriesRow31 z w := by
  apply Subtype.ext
  change
    framedEvenMatrix31 (powerEvenBasis31 Q) (powerOddBasis31 Q)
      (powerEvenBasis31 T) (powerOddBasis31 T) (x-z) (y-w) =
    framedEvenMatrix31 (powerEvenBasis31 Q) (powerOddBasis31 Q)
      (powerEvenBasis31 T) (powerOddBasis31 T) x y -
        framedEvenMatrix31 (powerEvenBasis31 Q) (powerOddBasis31 Q)
          (powerEvenBasis31 T) (powerOddBasis31 T) z w
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> simp [framedEvenMatrix31,Matrix.sub_apply]

#print axioms framedOddMatrix_grade31
#print axioms framedOddMatrix_boundary31
#print axioms framedPowerSeriesOddRow_d31
#print axioms framedPowerSeriesRow_sub31
end HigherReconstruction.PointRecovery.Morita.Z2.FiniteMF
end
