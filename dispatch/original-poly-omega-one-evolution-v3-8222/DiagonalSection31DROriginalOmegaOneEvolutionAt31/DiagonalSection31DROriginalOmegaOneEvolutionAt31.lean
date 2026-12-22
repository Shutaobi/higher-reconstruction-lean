import HigherReconstruction.DiagonalSection31DROriginalOmegaOneMixedAt31
import HigherReconstruction.DiagonalSection31DROriginalOmegaOneCutEvolutionIff31

/-! Summing the two actual form-one terms is independent of the
coefficient ring's numeric-grade reductions. The comparison below
only transports the actual tensor reads already proved at the cut. -/
noncomputable section
namespace HigherReconstruction.HRForms
open HigherReconstruction.OddRoof.CompletedInterval (bracket)
open scoped TensorProduct
variable {k : Type} [Field k] [CharZero k]

namespace Tower
omit [CharZero k] in
theorem omegaSignedOddAt_eq_neg31 (G : Tower k) (y : G.omegaOldWire31) (m : ℕ) :
    G.omegaSignedOddAt31 y m = -((Line.dpolyPiece31 k).lTensor (G.G m) (y.val m)) := by
  change (Line.dpolyPiece31 k).lTensor (G.G m) (-(y.val m)) = _
  exact map_neg _ _
end Tower

namespace Ops
omit [CharZero k] in
theorem omegaOne_curvCut_read31 (A : Ops k) (X : A.Zero 1) (m : ℕ) :
    (A.curv X 1).val m =
      (A.horizontal X 1).val m + (A.vertical X 1).val m +
        (2:k)⁻¹ • ((A.term X 1 0).val m + (A.term X 1 1).val m) := by
  let G := A.D (-(1:ℤ)+1+1)
  let proj := project (U:=Forms k 1) G.G G.down m
  change proj (A.horizontal X 1 + A.vertical X 1 + (2:k)⁻¹ • ∑ i : Fin 2, A.term X 1 i) =
    proj (A.horizontal X 1) + proj (A.vertical X 1) +
      (2:k)⁻¹ • (proj (A.term X 1 0) + proj (A.term X 1 1))
  rw [map_add, map_add, map_smul, map_sum, Fin.sum_univ_two]
end Ops

namespace Line
variable {U V : Type} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]

theorem evolution_fromOriginalReads31 (D : U →ₗ[k] V)
    (R : V →ₗ[k] U →ₗ[k] V) (L : U →ₗ[k] V →ₗ[k] V)
    (hs : ∀ v u, L u v = R v u)
    (x : V ⊗[k] Polynomial k) (y : U ⊗[k] Polynomial k)
    (y₁ : U ⊗[k] ↥(piece k 1 1))
    (H T B₀ B₁ C : V ⊗[k] Forms k 1)
    (hc : C = H + T + (2:k)⁻¹ • (B₀ + B₁))
    (hh : H = D.rTensor (Forms k 1) ((piece k 1 1).subtype.lTensor U y₁))
    (hv : T = (dpoly31 k).lTensor V (Polynomial.derivative.lTensor V x))
    (h₀ : B₀ = binary 1 (-1) 0 1 R ((polyPiece31 k).lTensor V x) y₁)
    (h₁ : B₁ = binary 1 0 1 0 L y₁ ((polyPiece31 k).lTensor V x))
    (hy : y₁ = -((dpolyPiece31 k).lTensor U y)) :
    C = 0 ↔ Polynomial.derivative.lTensor V x = D.rTensor (Polynomial k) y + bracket R x y := by
  rw [hc, hh, hv, h₀, h₁, hy, ← vertical_even_tensor31]
  exact cut_evolution_iff31 D R L hs x y

#print axioms Tower.omegaSignedOddAt_eq_neg31
#print axioms Ops.omegaOne_curvCut_read31
#print axioms evolution_fromOriginalReads31
end Line
end HigherReconstruction.HRForms
end
