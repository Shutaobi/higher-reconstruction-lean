import HigherReconstruction.DiagonalBRTVShapeParityLiteralInverse31
import HigherReconstruction.DiagonalBRTVLiteralOrlovTwoTerm31

/-! Check a square of actual original even literal matrices by its
precise two parity parts, using the already chosen coordinate changes. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
universe u v
variable {k : Type u} [Field k] {P : Type v} [CommRing P] {F : P}
variable (φ : k →+* P) {A B C D : Label F}
set_option maxRecDepth 4350

private abbrev shapeParitySquareLiteralTable31 (F : P) : Table.{u,v,v+1} k (Label F) :=
  (literal φ F).dg
local notation "L" => shapeParitySquareLiteralTable31 φ F

theorem shapeParityLiteralForward_zcomp_natural31
    (a : ShapeParityFactorEquiv31 A.down C.down) (b : ShapeParityFactorEquiv31 B.down D.down)
    (x : (L).ZMap A B 0) (y : (L).ZMap C D 0)
    (h₀ : ∀ w : A.down.size.part P 0, b.even (literalZeroBlock31 φ x.val 0 w) =
      literalZeroBlock31 φ y.val 0 (a.even w))
    (h₁ : ∀ w : A.down.size.part P (-1), b.odd (literalZeroBlock31 φ x.val (-1) w) =
      literalZeroBlock31 φ y.val (-1) (a.odd w)) :
    (L).zcomp (zero_add (0:ℤ)) (shapeParityLiteralForward31 φ b) x =
      (L).zcomp (zero_add (0:ℤ)) y (shapeParityLiteralForward31 φ a) := by
  classical
  apply Subtype.ext
  apply Subtype.ext
  change raw φ ((L).m (zero_add (0:ℤ)) (shapeParityLiteralForward31 φ b).val x.val) =
    raw φ ((L).m (zero_add (0:ℤ)) y.val (shapeParityLiteralForward31 φ a).val)
  rw [entry_mul,entry_mul]
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul,Matrix.toLin'_mul]
  apply shapeParityLinear_ext31 A.down.size
  · intro w
    let z := literalZeroBlock31 φ x.val 0 w
    change (shapeParityAssembleMatrix31 B.down.size D.down.size b.even.toLinearMap b.odd.toLinearMap).mulVec
      z.val = (raw φ y.val).mulVec
        ((shapeParityAssembleMatrix31 A.down.size C.down.size a.even.toLinearMap a.odd.toLinearMap).mulVec w.val)
    rw [shapeParityAssembleMatrix_mulVec31 B.down.size D.down.size,
      shapeParityAssembleMatrix_mulVec31 A.down.size C.down.size,
      shapeParityAssembleLinear_even31 B.down.size D.down.size,
      shapeParityAssembleLinear_even31 A.down.size C.down.size]
    exact congrArg Subtype.val (h₀ w)
  · intro w
    let z := literalZeroBlock31 φ x.val (-1) w
    change (shapeParityAssembleMatrix31 B.down.size D.down.size b.even.toLinearMap b.odd.toLinearMap).mulVec
      z.val = (raw φ y.val).mulVec
        ((shapeParityAssembleMatrix31 A.down.size C.down.size a.even.toLinearMap a.odd.toLinearMap).mulVec w.val)
    rw [shapeParityAssembleMatrix_mulVec31 B.down.size D.down.size,
      shapeParityAssembleMatrix_mulVec31 A.down.size C.down.size,
      shapeParityAssembleLinear_odd31 B.down.size D.down.size,
      shapeParityAssembleLinear_odd31 A.down.size C.down.size]
    exact congrArg Subtype.val (h₁ w)

#print axioms shapeParityLiteralForward_zcomp_natural31
end HigherReconstruction.PointRecovery.Morita.Z2
end
