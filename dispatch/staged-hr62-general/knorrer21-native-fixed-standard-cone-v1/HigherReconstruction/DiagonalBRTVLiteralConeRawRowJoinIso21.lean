import HigherReconstruction.DiagonalBRTVLiteralConeRawRowJoin31

/-! An actual rowwise inverse for the already verified standard
cone row graft. No additional finite basis or row ordering is chosen. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
universe u v w z a
variable {A : Type u} [CommRing A] {X : Type v} {Y : Type w} {U : Type z}

def literalConeRawRowSplit21 (x : Matrix (Y ⊕ X) U A) : Matrix Y U A × Matrix X U A :=
  (Matrix.of (fun i j => x (Sum.inl i) j),Matrix.of (fun i j => x (Sum.inr i) j))

variable {k : Type a} [Field k] [Algebra k A]

def literalConeRawRowJoinLinearEquiv21 :
    Matrix Y U A × Matrix X U A ≃ₗ[k] Matrix (Y ⊕ X) U A where
  toFun x := literalConeRawRowJoin31 x.1 x.2
  invFun := literalConeRawRowSplit21
  left_inv x := by
    apply Prod.ext
    · ext i j
      rfl
    · ext i j
      rfl
  right_inv x := by
    ext i j
    cases i <;> rfl
  map_add' x y := literalConeRawRowJoin_add31 x.1 y.1 x.2 y.2
  map_smul' a x := by
    ext i j
    cases i <;> rfl

theorem literalConeRawRowJoinLinearEquiv_apply21 (x : Matrix Y U A × Matrix X U A) :
    literalConeRawRowJoinLinearEquiv21 (k:=k) x = literalConeRawRowJoin31 x.1 x.2 :=
  rfl

#print axioms literalConeRawRowJoinLinearEquiv21
#print axioms literalConeRawRowJoinLinearEquiv_apply21
end HigherReconstruction.PointRecovery.Morita.Z2
end
