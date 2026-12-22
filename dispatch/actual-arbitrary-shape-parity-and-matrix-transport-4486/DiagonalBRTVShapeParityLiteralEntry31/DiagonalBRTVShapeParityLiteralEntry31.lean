import HigherReconstruction.DiagonalBRTVShapeParityAssemble31
import HigherReconstruction.DiagonalBRTVEntryFormula

/-! Extend the two parity maps to a degree-zero matrix between the
very same arbitrary original shapes, not between replacement frames. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] {F : A}

def shapeParityAssembleMatrix31 (s t : Shape)
    (f0 : s.part A 0 →ₗ[A] t.part A 0)
    (f1 : s.part A (-1) →ₗ[A] t.part A (-1)) : Matrix t.idx s.idx A := by
  classical
  exact LinearMap.toMatrix' (shapeParityAssembleLinear31 s t f0 f1)

theorem shapeParityAssembleMatrix_mulVec31 (s t : Shape)
    (f0 : s.part A 0 →ₗ[A] t.part A 0) (f1 : s.part A (-1) →ₗ[A] t.part A (-1))
    (x : s.idx → A) :
    (shapeParityAssembleMatrix31 s t f0 f1).mulVec x = shapeParityAssembleLinear31 s t f0 f1 x := by
  classical
  exact LinearMap.toMatrix'_mulVec (shapeParityAssembleLinear31 s t f0 f1) x

theorem shapeParityAssembleMatrix_grade31 (s t : Shape)
    (f0 : s.part A 0 →ₗ[A] t.part A 0) (f1 : s.part A (-1) →ₗ[A] t.part A (-1)) :
    shapeParityAssembleMatrix31 s t f0 f1 ∈ s.entries t A 0 := by
  classical
  apply (Shape.parity s t A _ 0).2
  intro a b h
  let col : s.idx → A := fun j => if j=b then 1 else 0
  have hc : shapeParityAssembleMatrix31 s t f0 f1 a b = shapeParityAssembleLinear31 s t f0 f1 col a :=
    LinearMap.toMatrix'_apply (shapeParityAssembleLinear31 s t f0 f1) a b
  rw [hc]
  by_cases h0 : s.w b % 2 = 0
  · let x : s.part A 0 := ⟨col,by
      intro j hj
      change (if j=b then (1:A) else 0)=0
      apply if_neg
      intro e
      subst j
      omega⟩
    have hh := congrFun (shapeParityAssembleLinear_even31 s t f0 f1 x) a
    exact hh.trans ((f0 x).property a (by omega))
  · let x : s.part A (-1) := ⟨col,by
      intro j hj
      change (if j=b then (1:A) else 0)=0
      apply if_neg
      intro e
      subst j
      omega⟩
    have hh := congrFun (shapeParityAssembleLinear_odd31 s t f0 f1 x) a
    exact hh.trans ((f1 x).property a (by omega))

def shapeParityAssembleLiteral31 (φ : k →+* A) {Q T : Label F}
    (f0 : Q.down.size.part A 0 →ₗ[A] T.down.size.part A 0)
    (f1 : Q.down.size.part A (-1) →ₗ[A] T.down.size.part A (-1)) :
    ((literal φ F).dg.hom Q T).X 0 :=
  ⟨shapeParityAssembleMatrix31 Q.down.size T.down.size f0 f1,
    shapeParityAssembleMatrix_grade31 Q.down.size T.down.size f0 f1⟩

#print axioms shapeParityAssembleMatrix_mulVec31
#print axioms shapeParityAssembleMatrix_grade31
#print axioms shapeParityAssembleLiteral31
end HigherReconstruction.PointRecovery.Morita.Z2
end
