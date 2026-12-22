import HigherReconstruction.DiagonalSection31DROriginalOmegaOneVerticalAt31
import HigherReconstruction.DiagonalSection31DROriginalOmegaOneMixedAt31
import HigherReconstruction.DiagonalSection31DROriginalOmegaOneCutEvolutionIff31

/-! The degree-one row of the same Ω₁ curvature, at its original
coefficient cut. It is the original polynomial derivative/evolution
equation under the crossed-sign symmetry of the two installed brackets. -/
noncomputable section
namespace HigherReconstruction.HRForms.Ops
open HigherReconstruction.OddRoof.CompletedInterval (bracket)
open scoped TensorProduct
variable {k : Type} [Field k] [CharZero k] (A : Ops k)

theorem omegaWireCoords_evolutionAt31
    (z : (A.D 1).omegaOldWire31 × (A.D 0).omegaOldWire31) (m : ℕ)
    (h : ∀ (v : (A.D 1).G m) (u : (A.D 0).G m), A.B (-1) 0 m u v = A.B 0 (-1) m v u) :
    (A.curv (A.omegaWireCoords31 z) 1).val m = 0 ↔
      Polynomial.derivative.lTensor ((A.D 1).G m) (z.1.val m) =
        (A.δ (-1) m).rTensor (Polynomial k) (z.2.val m) +
          bracket (A.B 0 (-1) m) (z.1.val m) (z.2.val m) := by
  let X : A.Zero 1 := A.omegaWireCoords31 z
  let V := (A.D 1).G m
  let U := (A.D 0).G m
  let x : V ⊗[k] Polynomial k := z.1.val m
  let y : U ⊗[k] Polynomial k := z.2.val m
  let x₀ := (Line.polyPiece31 k).lTensor V x
  let y₁ := (A.D 0).omegaSignedOddAt31 z.2 m
  let D : U →ₗ[k] V := A.δ (-1) m
  let R : V →ₗ[k] U →ₗ[k] V := A.B 0 (-1) m
  let L : U →ₗ[k] V →ₗ[k] V := A.B (-1) 0 m
  have hneg : y₁ = -(Line.dpolyPiece31 k).lTensor U y :=
    (A.omegaWireCoords_signedOddAt31 z m).symm.trans (A.omegaWireCoords_odd_at31 z m)
  have hh : (A.horizontal X 1).val m = D.rTensor (Forms k 1) ((piece k 1 1).subtype.lTensor U y₁) := by
    change D.rTensor (Forms k 1) ((piece k 1 1).subtype.lTensor U ((X 1).val m)) = _
    rw [A.omegaWireCoords_signedOddAt31 z m]
  have hv : (A.vertical X 1).val m = (d k 1).lTensor V ((Line.poly31 k).toLinearMap.lTensor V x) :=
    (A.omegaWireCoords_verticalAt31 z m).trans (Line.vertical_even_tensor31 x).symm
  have hb : (A.term X 1 0).val m = binary 1 (-1) 0 1 R x₀ y₁ ∧
      (A.term X 1 1).val m = binary 1 0 1 0 L y₁ x₀ :=
    A.omegaWireCoords_mixedAt31 z m
  let G := A.D 1
  let proj := project (U:=Forms k 1) G.G G.down m
  have hc : (A.curv X 1).val m =
      (A.horizontal X 1).val m + (A.vertical X 1).val m +
        (2:k)⁻¹ • ((A.term X 1 0).val m + (A.term X 1 1).val m) := by
    change proj (A.horizontal X 1 + A.vertical X 1 + (2:k)⁻¹ • ∑ i : Fin 2, A.term X 1 i) =
      proj (A.horizontal X 1) + proj (A.vertical X 1) +
        (2:k)⁻¹ • (proj (A.term X 1 0) + proj (A.term X 1 1))
    rw [map_add, map_add, map_smul, map_sum, Fin.sum_univ_two]
  change (A.curv X 1).val m = 0 ↔ Polynomial.derivative.lTensor V x =
    D.rTensor (Polynomial k) y + bracket R x y
  rw [hc, hh, hv, hb.1, hb.2, hneg]
  exact Line.cut_evolution_iff31 D R L h x y

#print axioms omegaWireCoords_evolutionAt31
end HigherReconstruction.HRForms.Ops
end
