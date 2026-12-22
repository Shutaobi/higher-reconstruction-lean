import HigherReconstruction.DiagonalBRTVLiteralParityGlue31
import HigherReconstruction.DiagonalBRTVLiteralCokerLiftBlocks31
import HigherReconstruction.DiagonalBRTVLiteralCokerBoundary31

/-! If the ordinary literal cokernel map is zero, an actual degree -1
literal matrix gives the boundary. This is the original signed
d_T h + h d_Q differential, not a stable-quotient hypothesis. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
universe u v
variable {k : Type u} [Field k] {B : Type v} [CommRing B] {f : B}
variable (φ : k →+* B) {Q T : Label f}
variable (x : (literal φ f).dg.ZMap Q T 0)
variable (h : Q.down.size.part B 0 →ₗ[B] T.down.size.part B (-1))
variable (he : ∀ z, literalZeroBlock31 φ x.val 0 z = T.down.d₁ (h z))
variable (ho : ∀ z, literalZeroBlock31 φ x.val (-1) z = h (Q.down.d₁ z))
set_option maxHeartbeats 950000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

private abbrev offZero31 (Q T : Label f) :
    Q.down.size.part B (-1) →ₗ[B] T.down.size.part B 0 := 0

include he ho in
private theorem literalZeroCoker_homotopy_eval31 (z : Q.down.size.idx → B) :
    T.down.D.mulVecLin (glueParityLinear31 h (offZero31 Q T) z) +
      glueParityLinear31 h (offZero31 Q T) (Q.down.D.mulVecLin z) =
      (raw φ x.val).mulVecLin z := by
  let ze := Q.down.size.partProject31 0 z
  let zo := Q.down.size.partProject31 (-1) z
  have hs : ze.val+zo.val=z := Q.down.size.partProject_parity_sum31 z
  let G := glueParityLinear31 h (offZero31 Q T)
  have le : T.down.D.mulVecLin (G ze.val) + G (Q.down.D.mulVecLin ze.val) =
      (raw φ x.val).mulVecLin ze.val := by
    change T.down.D.mulVecLin (glueParityLinear31 h (offZero31 Q T) ze.val) +
      glueParityLinear31 h (offZero31 Q T) (Q.down.d₀ ze).val =
      (literalZeroBlock31 φ x.val 0 ze).val
    rw [glueParityLinear_even31,glueParityLinear_odd31]
    exact (add_zero _).trans (congrArg Subtype.val (he ze).symm)
  have lo : T.down.D.mulVecLin (G zo.val) + G (Q.down.D.mulVecLin zo.val) =
      (raw φ x.val).mulVecLin zo.val := by
    change T.down.D.mulVecLin (glueParityLinear31 h (offZero31 Q T) zo.val) +
      glueParityLinear31 h (offZero31 Q T) (Q.down.d₁ zo).val =
      (literalZeroBlock31 φ x.val (-1) zo).val
    rw [glueParityLinear_odd31,glueParityLinear_even31]
    rw [show (offZero31 Q T zo).val = (0 : T.down.size.idx → B) from rfl,map_zero]
    exact (zero_add _).trans (congrArg Subtype.val (ho zo).symm)
  calc
    _ = T.down.D.mulVecLin (G (ze.val+zo.val)) + G (Q.down.D.mulVecLin (ze.val+zo.val)) :=
      congrArg (fun y => T.down.D.mulVecLin (G y) + G (Q.down.D.mulVecLin y)) hs.symm
    _ = (T.down.D.mulVecLin (G ze.val) + G (Q.down.D.mulVecLin ze.val)) +
        (T.down.D.mulVecLin (G zo.val) + G (Q.down.D.mulVecLin zo.val)) := by
      simp only [map_add]
      ac_rfl
    _ = (raw φ x.val).mulVecLin (ze.val+zo.val) := by rw [le,lo,map_add]
    _ = _ := congrArg (raw φ x.val).mulVecLin hs

include he ho in
private theorem literalZeroCoker_homotopy_matrix31 :
    T.down.D * glueParityMatrix31 h (offZero31 Q T) +
      glueParityMatrix31 h (offZero31 Q T) * Q.down.D = raw φ x.val := by
  classical
  apply Matrix.toLin'.injective
  have hG : Matrix.toLin' (glueParityMatrix31 h (offZero31 Q T)) = glueParityLinear31 h (offZero31 Q T) :=
    LinearMap.ext (glueParityMatrix_eval31 h (offZero31 Q T))
  rw [map_add,Matrix.toLin'_mul,Matrix.toLin'_mul,hG]
  exact LinearMap.ext (literalZeroCoker_homotopy_eval31 φ x h he ho)

theorem literalZeroCoker_boundary31 (hnz : Function.Injective (fun p : B => f*p))
    (hx : literalClosedToCoker31 φ x = 0) :
    ∃ y : ((literal φ f).dg.hom Q T).X (-1),
      ((literal φ f).dg.hom Q T).d (-1) y = x.val := by
  have hz (z : Q.down.size.part B 0) :
      (LinearMap.range T.down.d₁).mkQ (literalZeroBlock31 φ x.val 0 z) = 0 :=
    (literalClosedToCoker_mk31 φ x z).symm.trans
      (congrArg (fun g : Q.down.cok →ₗ[B] T.down.cok => g ((LinearMap.range Q.down.d₁).mkQ z)) hx)
  obtain ⟨H,hE,hO⟩ := Q.down.cokerMap_zero_blockHomotopy31 T.down hnz
    (literalZeroBlock31 φ x.val 0) (literalZeroBlock31 φ x.val (-1)) (literalClosed_d₁31 φ x) hz
  let y : ((literal φ f).dg.hom Q T).X (-1) :=
    glueParityMatrixHom31 H (offZero31 Q T) (-1) rfl (by decide)
  refine ⟨y,?_⟩
  apply Subtype.ext
  change raw φ (literalBoundaryCycle31 φ y).val = raw φ x.val
  rw [literalBoundary_raw31]
  exact literalZeroCoker_homotopy_matrix31 φ x H hE hO

#print axioms literalZeroCoker_homotopy_eval31
#print axioms literalZeroCoker_homotopy_matrix31
#print axioms literalZeroCoker_boundary31
end HigherReconstruction.PointRecovery.Morita.Z2
end
