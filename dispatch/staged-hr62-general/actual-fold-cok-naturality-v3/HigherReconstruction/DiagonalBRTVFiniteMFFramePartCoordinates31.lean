import HigherReconstruction.DiagonalBRTVFiniteMFLiteralFraming31
import HigherReconstruction.DiagonalBRTVLiteralClosedCokerMap31

/-! The two coordinate blocks of the chosen genuine frame, with their
actual d₁ and strict even-arrow matrix readback. -/

noncomputable section
open scoped Classical
namespace HigherReconstruction.PointRecovery.Morita.Z2.FiniteMF
open FormalDiagonalHessian
universe u v
set_option maxRecDepth 4600

section Ring
variable {A : Type v} [CommRing A] {f : A} {Q : FiniteMF A f}
variable {B C : Type} [Fintype B] [Fintype C]
variable (b : Module.Basis B A Q.E) (c : Module.Basis C A Q.O)

def frameEvenCoordinates31 : (Q.framed b c).size.part A 0 ≃ₗ[A] (B → A) where
  toFun u := fun i => u.val (Sum.inl i)
  invFun v := ⟨Sum.elim v (fun _ => 0),by
    rintro (i|i) hi
    · exact (hi (show 2*(((0:ℤ)+0)/2)=0+0 by decide)).elim
    · rfl⟩
  left_inv u := by
    apply Subtype.ext
    funext i
    rcases i with i|i
    · rfl
    · exact (u.property (Sum.inr i) (show 2*(((0:ℤ)+1)/2) ≠ 0+1 by decide)).symm
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def frameOddCoordinates31 : (Q.framed b c).size.part A (-1) ≃ₗ[A] (C → A) where
  toFun u := fun i => u.val (Sum.inr i)
  invFun v := ⟨Sum.elim (fun _ => 0) v,by
    rintro (i|i) hi
    · rfl
    · exact (hi (show 2*(((-1:ℤ)+1)/2) = -1+1 by decide)).elim⟩
  left_inv u := by
    apply Subtype.ext
    funext i
    rcases i with i|i
    · exact (u.property (Sum.inl i) (show 2*(((-1:ℤ)+0)/2) ≠ -1+0 by decide)).symm
    · rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def frameEvenPartEquiv31 : (Q.framed b c).size.part A 0 ≃ₗ[A] Q.E :=
  (frameEvenCoordinates31 b c).trans b.equivFun.symm

def frameOddPartEquiv31 : (Q.framed b c).size.part A (-1) ≃ₗ[A] Q.O :=
  (frameOddCoordinates31 b c).trans c.equivFun.symm

theorem framePart_d₁31 (z : (Q.framed b c).size.part A (-1)) :
    frameEvenPartEquiv31 b c ((Q.framed b c).d₁ z) = Q.d₁ (frameOddPartEquiv31 b c z) := by
  apply b.equivFun.injective
  simp only [frameEvenPartEquiv31,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  change (Q.blocks b c).mulVec z.val ∘ Sum.inl = b.equivFun (Q.d₁ (frameOddPartEquiv31 b c z))
  rw [blocks,Matrix.fromBlocks_mulVec,Matrix.zero_mulVec,zero_add]
  change (LinearMap.toMatrix c b Q.d₁).mulVec (z.val ∘ Sum.inr) =
    b.equivFun (Q.d₁ (frameOddPartEquiv31 b c z))
  rw [show z.val ∘ Sum.inr = c.equivFun (frameOddPartEquiv31 b c z) from
    (c.equivFun.apply_symm_apply (frameOddCoordinates31 b c z)).symm]
  exact LinearMap.toMatrix_mulVec_repr c b Q.d₁ _
end Ring

variable {k I : Type u} [Field k] [Fintype I] {F : P k I}
variable {Q T : FiniteMF (P k I) F}

theorem framedPowerSeriesEvenBlock31
    (x : Q.E →ₗ[P k I] T.E) (y : Q.O →ₗ[P k I] T.O)
    (h₀ : T.d₀.comp x = y.comp Q.d₀) (h₁ : T.d₁.comp y = x.comp Q.d₁)
    (z : (framedPowerSeriesLabel31 Q).down.size.part (P k I) 0) :
    frameEvenPartEquiv31 (powerEvenBasis31 T) (powerOddBasis31 T)
      (literalZeroBlock31 (algebraMap k (P k I)) (framedPowerSeriesClosed31 x y h₀ h₁).val 0 z) =
      x (frameEvenPartEquiv31 (powerEvenBasis31 Q) (powerOddBasis31 Q) z) := by
  apply (powerEvenBasis31 T).equivFun.injective
  simp only [frameEvenPartEquiv31,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  change
    (Z2.raw (algebraMap k (P k I)) (framedPowerSeriesClosed31 x y h₀ h₁).val).mulVec z.val ∘ Sum.inl =
      (powerEvenBasis31 T).equivFun (x (frameEvenPartEquiv31 (powerEvenBasis31 Q) (powerOddBasis31 Q) z))
  rw [framedPowerSeriesClosed_raw31,framedEvenMatrix31,Matrix.fromBlocks_mulVec,Matrix.zero_mulVec,add_zero]
  let w := frameEvenPartEquiv31 (powerEvenBasis31 Q) (powerOddBasis31 Q) z
  have hz : z.val ∘ Sum.inl = (powerEvenBasis31 Q).equivFun w :=
    ((powerEvenBasis31 Q).equivFun.apply_symm_apply
      (frameEvenCoordinates31 (powerEvenBasis31 Q) (powerOddBasis31 Q) z)).symm
  have he :
      (LinearMap.toMatrix (powerEvenBasis31 Q) (powerEvenBasis31 T) x).mulVec (z.val ∘ Sum.inl) =
        (powerEvenBasis31 T).equivFun (x w) := by
    rw [hz]
    exact LinearMap.toMatrix_mulVec_repr (powerEvenBasis31 Q) (powerEvenBasis31 T) x w
  funext i
  rw [Function.comp_apply,Sum.elim_inl]
  exact congrFun he i

#print axioms frameEvenCoordinates31
#print axioms frameOddCoordinates31
#print axioms framePart_d₁31
#print axioms framedPowerSeriesEvenBlock31
end HigherReconstruction.PointRecovery.Morita.Z2.FiniteMF
end
