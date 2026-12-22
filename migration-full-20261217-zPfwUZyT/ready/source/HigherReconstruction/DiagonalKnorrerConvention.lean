import HigherReconstruction.DiagonalKnorrerStable
import HigherReconstruction.DiagonalKnorrerPrinted
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
universe z
variable {J : Type z}



namespace Z2
open DiagonalRect LaurentEvaluateOne

namespace Knorrer
open Matrix
open scoped Classical
set_option maxRecDepth 4300
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 160000
variable {A C : Type v} [CommRing A] [CommRing C]
    {s t d : Shape} {f : A} {m r : ℤ}
variable (φ : k →+* A) (ψ : k →+* C) (ρ : A →+* C) (h : ρ.comp φ = ψ)
    (y w : C) {X Y Z : Label f}


/-- Identity on the old even basis and new even sector, with changed
sign on the old even basis in the *second* summand (new odd).
Thus on (old odd,old even)→(old even,old odd) the upper-right
entry is −y, the lower-left is w, and the reverse gets y,−w.
This is the hyperbolic convention in arXiv:2609.37839v3 (2.1),
with u=w, v=y. -/
theorem object_convention (Q : Label f) :
    gauge (C:=C) Q.down.size *
      (show Matrix (Q.down.size.idx ⊕ Q.down.size.idx) (Q.down.size.idx ⊕ Q.down.size.idx) C
        from (obj ρ y w Q).down.D) * gauge Q.down.size =
      printed y w Q.down.size (Q.down.D.map ρ) :=
  conjugate y w _ (grade_map ρ Q.down.odd)

theorem arrow_convention (x : ((literal φ f).dg.hom X Y).X n) :
    gauge (C:=C) Y.down.size *
      (show Matrix (Y.down.size.idx ⊕ Y.down.size.idx) (X.down.size.idx ⊕ X.down.size.idx) C
        from raw ψ (app φ ψ ρ y w h X Y n x)) * gauge X.down.size =
      fromBlocks ((raw φ x).map ρ) 0 0 ((raw φ x).map ρ) :=
  conjugate_map ρ (raw φ x) x.property

theorem left_up (D : Matrix s.idx s.idx C) (i : s.idx) (h : s.w i % 2 = 0) :
    printed y w s D (.inl i) (.inr i) = -y ∧
      printed y w s D (.inr i) (.inl i) = -w := by
  simp only [printed,parity,fromBlocks_apply₁₂,fromBlocks_apply₂₁,Matrix.smul_apply,
    Matrix.diagonal_apply_eq,smul_eq_mul]
  rw [if_pos h]
  simp

theorem left_down (D : Matrix s.idx s.idx C) (i : s.idx) (h : s.w i % 2 ≠ 0) :
    printed y w s D (.inl i) (.inr i) = y ∧
      printed y w s D (.inr i) (.inl i) = w := by
  simp only [printed,parity,fromBlocks_apply₁₂,fromBlocks_apply₂₁,Matrix.smul_apply,
    Matrix.diagonal_apply_eq,smul_eq_mul]
  rw [if_neg h]
  simp

#print axioms object_convention
#print axioms arrow_convention

end Knorrer
end Z2
end HigherReconstruction.PointRecovery.Morita
end
