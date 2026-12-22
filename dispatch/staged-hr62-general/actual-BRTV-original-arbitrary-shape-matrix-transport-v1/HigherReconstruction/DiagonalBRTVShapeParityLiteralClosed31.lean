import HigherReconstruction.DiagonalBRTVShapeParityLiteralEntry31

/-! Commuting with the actual δ₀ and δ₁ is sufficient for the exact
even matrix assembled between the same Factor labels to be closed. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] {F : A}

theorem shapeParityAssembleLinear_intertwines31 (Q T : Factor A F)
    (f0 : Q.size.part A 0 →ₗ[A] T.size.part A 0)
    (f1 : Q.size.part A (-1) →ₗ[A] T.size.part A (-1))
    (h0 : T.d₀.comp f0 = f1.comp Q.d₀) (h1 : T.d₁.comp f1 = f0.comp Q.d₁) :
    (T.D.mulVecLin).comp (shapeParityAssembleLinear31 Q.size T.size f0 f1) =
      (shapeParityAssembleLinear31 Q.size T.size f0 f1).comp Q.D.mulVecLin := by
  let L := shapeParityAssembleLinear31 Q.size T.size f0 f1
  apply shapeParityLinear_ext31 Q.size
  · intro x
    change T.D.mulVecLin (L x.val) = L (Q.D.mulVecLin x.val)
    calc
      _ = T.D.mulVecLin (f0 x).val :=
        congrArg T.D.mulVecLin (shapeParityAssembleLinear_even31 Q.size T.size f0 f1 x)
      _ = (T.d₀ (f0 x)).val := rfl
      _ = (f1 (Q.d₀ x)).val := congrArg Subtype.val (LinearMap.congr_fun h0 x)
      _ = L (Q.d₀ x).val := (shapeParityAssembleLinear_odd31 Q.size T.size f0 f1 (Q.d₀ x)).symm
      _ = _ := rfl
  · intro x
    change T.D.mulVecLin (L x.val) = L (Q.D.mulVecLin x.val)
    calc
      _ = T.D.mulVecLin (f1 x).val :=
        congrArg T.D.mulVecLin (shapeParityAssembleLinear_odd31 Q.size T.size f0 f1 x)
      _ = (T.d₁ (f1 x)).val := rfl
      _ = (f0 (Q.d₁ x)).val := congrArg Subtype.val (LinearMap.congr_fun h1 x)
      _ = L (Q.d₁ x).val := (shapeParityAssembleLinear_even31 Q.size T.size f0 f1 (Q.d₁ x)).symm
      _ = _ := rfl

theorem shapeParityAssembleMatrix_intertwines31 (Q T : Factor A F)
    (f0 : Q.size.part A 0 →ₗ[A] T.size.part A 0)
    (f1 : Q.size.part A (-1) →ₗ[A] T.size.part A (-1))
    (h0 : T.d₀.comp f0 = f1.comp Q.d₀) (h1 : T.d₁.comp f1 = f0.comp Q.d₁) :
    T.D * shapeParityAssembleMatrix31 Q.size T.size f0 f1 =
      shapeParityAssembleMatrix31 Q.size T.size f0 f1 * Q.D := by
  classical
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul,Matrix.toLin'_mul]
  change T.D.mulVecLin.comp (Matrix.toLin' (shapeParityAssembleMatrix31 Q.size T.size f0 f1)) =
    (Matrix.toLin' (shapeParityAssembleMatrix31 Q.size T.size f0 f1)).comp Q.D.mulVecLin
  unfold shapeParityAssembleMatrix31
  rw [Matrix.toLin'_toMatrix']
  exact shapeParityAssembleLinear_intertwines31 Q T f0 f1 h0 h1

def shapeParityAssembleClosed31 (φ : k →+* A) {Q T : Label F}
    (f0 : Q.down.size.part A 0 →ₗ[A] T.down.size.part A 0)
    (f1 : Q.down.size.part A (-1) →ₗ[A] T.down.size.part A (-1))
    (h0 : T.down.d₀.comp f0 = f1.comp Q.down.d₀)
    (h1 : T.down.d₁.comp f1 = f0.comp Q.down.d₁) : (literal φ F).dg.ZMap Q T 0 :=
  ⟨shapeParityAssembleLiteral31 φ f0 f1,by
    apply Subtype.ext
    change raw φ (((literal φ F).dg.hom Q T).d 0 (shapeParityAssembleLiteral31 φ f0 f1)) = 0
    rw [entry_d]
    change T.down.D * shapeParityAssembleMatrix31 Q.down.size T.down.size f0 f1 -
      shapeParityAssembleMatrix31 Q.down.size T.down.size f0 f1 * Q.down.D = 0
    exact sub_eq_zero.mpr (shapeParityAssembleMatrix_intertwines31 Q.down T.down f0 f1 h0 h1)⟩

#print axioms shapeParityAssembleLinear_intertwines31
#print axioms shapeParityAssembleMatrix_intertwines31
#print axioms shapeParityAssembleClosed31
end HigherReconstruction.PointRecovery.Morita.Z2
end
