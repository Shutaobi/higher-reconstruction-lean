import HigherReconstruction.DiagonalBRTVShapeParityLiteralEntry31

/-! Reassembly respects the literal compositions and units, without
choosing representatives of H⁰. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
universe v
variable {A : Type v} [CommRing A]

theorem shapeParityAssembleLinear_comp31 (s t u : Shape)
    (f0 : s.part A 0 →ₗ[A] t.part A 0) (f1 : s.part A (-1) →ₗ[A] t.part A (-1))
    (g0 : t.part A 0 →ₗ[A] u.part A 0) (g1 : t.part A (-1) →ₗ[A] u.part A (-1)) :
    (shapeParityAssembleLinear31 t u g0 g1).comp (shapeParityAssembleLinear31 s t f0 f1) =
      shapeParityAssembleLinear31 s u (g0.comp f0) (g1.comp f1) := by
  apply shapeParityLinear_ext31 s
  · intro x
    change shapeParityAssembleLinear31 t u g0 g1 (shapeParityAssembleLinear31 s t f0 f1 x.val) = _
    rw [shapeParityAssembleLinear_even31 s t f0 f1 x,shapeParityAssembleLinear_even31 t u g0 g1]
    exact (shapeParityAssembleLinear_even31 s u (g0.comp f0) (g1.comp f1) x).symm
  · intro x
    change shapeParityAssembleLinear31 t u g0 g1 (shapeParityAssembleLinear31 s t f0 f1 x.val) = _
    rw [shapeParityAssembleLinear_odd31 s t f0 f1 x,shapeParityAssembleLinear_odd31 t u g0 g1]
    exact (shapeParityAssembleLinear_odd31 s u (g0.comp f0) (g1.comp f1) x).symm

theorem shapeParityAssembleLinear_id31 (s : Shape) :
    shapeParityAssembleLinear31 s s (A:=A) LinearMap.id LinearMap.id = LinearMap.id := by
  apply shapeParityLinear_ext31 s
  · exact shapeParityAssembleLinear_even31 s s LinearMap.id LinearMap.id
  · exact shapeParityAssembleLinear_odd31 s s LinearMap.id LinearMap.id

theorem shapeParityAssembleMatrix_comp31 (s t u : Shape)
    (f0 : s.part A 0 →ₗ[A] t.part A 0) (f1 : s.part A (-1) →ₗ[A] t.part A (-1))
    (g0 : t.part A 0 →ₗ[A] u.part A 0) (g1 : t.part A (-1) →ₗ[A] u.part A (-1)) :
    shapeParityAssembleMatrix31 t u g0 g1 * shapeParityAssembleMatrix31 s t f0 f1 =
      shapeParityAssembleMatrix31 s u (g0.comp f0) (g1.comp f1) := by
  classical
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul]
  unfold shapeParityAssembleMatrix31
  simp only [Matrix.toLin'_toMatrix']
  exact shapeParityAssembleLinear_comp31 s t u f0 f1 g0 g1

theorem shapeParityAssembleMatrix_id31 (s : Shape) [DecidableEq s.idx] :
    shapeParityAssembleMatrix31 s s (A:=A) LinearMap.id LinearMap.id = 1 := by
  apply Matrix.toLin'.injective
  have h : Matrix.toLin' (shapeParityAssembleMatrix31 s s (A:=A) LinearMap.id LinearMap.id) =
      shapeParityAssembleLinear31 s s (A:=A) LinearMap.id LinearMap.id :=
    LinearMap.ext (shapeParityAssembleMatrix_mulVec31 s s LinearMap.id LinearMap.id)
  exact h.trans ((shapeParityAssembleLinear_id31 (A:=A) s).trans Matrix.toLin'_one.symm)

#print axioms shapeParityAssembleMatrix_comp31
#print axioms shapeParityAssembleMatrix_id31
end HigherReconstruction.PointRecovery.Morita.Z2
end
