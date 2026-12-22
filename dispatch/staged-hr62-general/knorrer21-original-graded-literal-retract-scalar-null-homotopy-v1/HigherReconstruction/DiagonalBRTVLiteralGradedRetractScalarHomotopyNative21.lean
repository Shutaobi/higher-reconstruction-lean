import HigherReconstruction.DiagonalBRTVLiteralGradedRetractScalarHomotopyRaw21
import HigherReconstruction.DiagonalBRTVLiteralMatrixSlot31
import HigherReconstruction.DiagonalBRTVLiteralFiniteClosedMatrixTree21

/-! A scalar boundary passes back through the actual native graded
retract node of the fixed literal tree. The new degree-minus-one
cochain is built from the original arrows and checked by the actual
entry differential, not by replacing the retract up to isomorphism. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open DiagonalWeights
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] (φ : k →+* A) {F : A}
private abbrev literalGradedScalarRetractTable21 (φ : k →+* A) (F : A) := (literal φ F).dg
local notation "L₀" => literalGradedScalarRetractTable21 φ F
variable {X Y : Label F} {n : ℤ}

def literalFiniteClosedRetractScalarId21 (X : Label F) (a : A) : ((L₀).hom X X).X 0 :=
  let x := literalMatrixToSlot31 φ X X 0 ((L₀).id X)
  literalMatrixFromSlot31 φ X X 0 ⟨a • x.val,Submodule.smul_mem _ a x.property⟩

private theorem literalFiniteClosedRetractScalarId_raw21 (X : Label F) (a : A) :
    raw φ (literalFiniteClosedRetractScalarId21 φ X a) = a • raw φ ((L₀).id X) := by
  simp only [literalFiniteClosedRetractScalarId21,literalMatrixFromSlot_raw31,literalMatrixToSlot_val31]

private theorem literalGradedRetract_twistGrade21 (S T : Shape) (n m : ℤ)
    (x : S.entries T A m) : twist n x.val ∈ S.entries T A m := by
  unfold twist
  split
  · exact x.property
  · exact Submodule.neg_mem _ x.property

def literalGradedRetractScalarHomotopyNative21 (a : A)
    (r : (L₀).FiniteClosedGradedRetract21 X Y n) (H : ((L₀).hom Y Y).X (-1)) :
    ((L₀).hom X X).X (-1) :=
  let t := (L₀).m (show (-n)+(n-1) = (-1:ℤ) by omega) r.proj.val
    ((L₀).m (show (-1:ℤ)+n = n-1 by omega) H r.inc.val)
  let x := literalMatrixToSlot31 φ X X (-1) t
  let y := literalMatrixToSlot31 φ X X (-1) r.homotopy
  literalMatrixFromSlot31 φ X X (-1) ⟨twist n x.val-a • y.val,
    Submodule.sub_mem _ (literalGradedRetract_twistGrade21 X.down.size X.down.size n (-1) x)
      (Submodule.smul_mem _ a y.property)⟩

private theorem literalGradedRetractScalarHomotopy_rawRead21 (a : A)
    (r : (L₀).FiniteClosedGradedRetract21 X Y n) (H : ((L₀).hom Y Y).X (-1)) :
    raw φ (literalGradedRetractScalarHomotopyNative21 φ a r H) =
      twist n (raw φ r.proj.val * (raw φ H * raw φ r.inc.val)) - a • raw φ r.homotopy := by
  simp only [literalGradedRetractScalarHomotopyNative21,literalMatrixFromSlot_raw31,
    literalMatrixToSlot_val31,entry_mul]

private theorem literalGradedRetract_scalarMinusOne21 {M : Type*} [AddCommGroup M] (x : M) :
    twist (-1) x = -x := rfl

theorem literalGradedRetractScalarHomotopy_app21 (a : A)
    (r : (L₀).FiniteClosedGradedRetract21 X Y n) (H : ((L₀).hom Y Y).X (-1))
    (hH : ((L₀).hom Y Y).d (-1) H = literalFiniteClosedRetractScalarId21 φ Y a) :
    ((L₀).hom X X).d (-1) (literalGradedRetractScalarHomotopyNative21 φ a r H) =
      literalFiniteClosedRetractScalarId21 φ X a := by
  classical
  have hi : Y.down.D * raw φ r.inc.val = twist n (raw φ r.inc.val * X.down.D) := by
    have e := (congrArg (raw φ (q:=X) (r:=Y) (n:=n+1)) r.inc.property).trans
      (literalMatrixRaw_zero31 φ X Y (n+1))
    rw [entry_d] at e
    exact sub_eq_zero.mp e
  have hp : X.down.D * raw φ r.proj.val = twist (-n) (raw φ r.proj.val * Y.down.D) := by
    have e := (congrArg (raw φ (q:=Y) (r:=X) (n:=(-n)+1)) r.proj.property).trans
      (literalMatrixRaw_zero31 φ Y X ((-n)+1))
    rw [entry_d] at e
    exact sub_eq_zero.mp e
  have hR : X.down.D * raw φ r.homotopy + raw φ r.homotopy * X.down.D =
      raw φ r.proj.val * raw φ r.inc.val - 1 := by
    have e := congrArg (raw φ (q:=X) (r:=X) (n:=0)) r.equation
    rw [entry_d,literalMatrixRaw_sub31,entry_mul,entry_id,
      literalGradedRetract_scalarMinusOne21,sub_neg_eq_add] at e
    exact e
  have hY : Y.down.D * raw φ H + raw φ H * Y.down.D = a • (1 : Matrix Y.down.size.idx Y.down.size.idx A) := by
    have e := congrArg (raw φ (q:=Y) (r:=Y) (n:=0)) hH
    rw [entry_d,literalFiniteClosedRetractScalarId_raw21,entry_id,
      literalGradedRetract_scalarMinusOne21,sub_neg_eq_add] at e
    exact e
  apply literalMatrixRaw_injective31 φ X X 0
  rw [entry_d,literalGradedRetractScalarHomotopy_rawRead21,literalFiniteClosedRetractScalarId_raw21,
    entry_id,literalGradedRetract_scalarMinusOne21,sub_neg_eq_add]
  exact literalGradedRetractScalarHomotopyRaw21 n a X.down.D (raw φ r.homotopy)
    Y.down.D (raw φ H) (raw φ r.inc.val) (raw φ r.proj.val) hi hp hR hY

theorem literalFiniteClosedRetractScalarNull21 (a : A)
    (r : (L₀).FiniteClosedRetractNode21 X Y)
    (h : ∃ H : ((L₀).hom Y Y).X (-1),
      ((L₀).hom Y Y).d (-1) H = literalFiniteClosedRetractScalarId21 φ Y a) :
    ∃ H : ((L₀).hom X X).X (-1),
      ((L₀).hom X X).d (-1) H = literalFiniteClosedRetractScalarId21 φ X a := by
  obtain ⟨H,hH⟩ := h
  exact ⟨literalGradedRetractScalarHomotopyNative21 φ a r.2 H,
    literalGradedRetractScalarHomotopy_app21 φ a r.2 H hH⟩

#print axioms literalFiniteClosedRetractScalarId21
#print axioms literalGradedRetractScalarHomotopyNative21
#print axioms literalGradedRetractScalarHomotopy_app21
#print axioms literalFiniteClosedRetractScalarNull21
end HigherReconstruction.PointRecovery.Morita.Z2
end
