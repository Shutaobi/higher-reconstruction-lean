import HigherReconstruction.DiagonalBRTVOriginalTableRawSumDegreeRules31

/-! Actual original ordered associativity and unit on the entire
finite direct sums, by induction on the three genuine raw sums. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita
universe u v
variable {k : Type u} [Field k] {S : Type v} (T : Table.{u,u,v} k S) {A B C D : S}

theorem actualTableRawSumMul_assoc_at31 {l m n : ℤ}
    (x : (T.hom C D).X l) (y : (T.hom B C).X m) (z : (T.hom A B).X n) :
    actualTableRawSumMul31 T
      (actualTableRawSumMul31 T (actualTableRawSumIn31 T C D l x)
        (actualTableRawSumIn31 T B C m y)) (actualTableRawSumIn31 T A B n z) =
    actualTableRawSumMul31 T (actualTableRawSumIn31 T C D l x)
      (actualTableRawSumMul31 T (actualTableRawSumIn31 T B C m y)
        (actualTableRawSumIn31 T A B n z)) := by
  have e : l+(m+n)=(l+m)+n := (add_assoc l m n).symm
  rw [actualTableRawSumMul_at31 T x y,actualTableRawSumMul_at31 T (T.m rfl x y) z,
    actualTableRawSumMul_at31 T y z,actualTableRawSumMul_at_to31 T e x (T.m rfl y z)]
  exact congrArg (actualTableRawSumIn31 T A D ((l+m)+n)) (T.assoc rfl rfl x y z)

theorem actualTableRawSumMul_assoc31
    (x : actualTableRawSum31 T C D) (y : actualTableRawSum31 T B C) (z : actualTableRawSum31 T A B) :
    actualTableRawSumMul31 T (actualTableRawSumMul31 T x y) z =
      actualTableRawSumMul31 T x (actualTableRawSumMul31 T y z) := by
  refine DirectSum.induction_on x ?_ ?_ ?_
  · simp
  · intro l a
    refine DirectSum.induction_on y ?_ ?_ ?_
    · simp
    · intro m b
      refine DirectSum.induction_on z ?_ ?_ ?_
      · simp
      · intro n c
        exact actualTableRawSumMul_assoc_at31 T a b c
      · intro r s hr hs
        simp [hr,hs]
    · intro r s hr hs
      simp [hr,hs]
  · intro r s hr hs
    simp [hr,hs]

theorem actualTableRawSumMul_leftUnit31 (x : actualTableRawSum31 T A B) :
    actualTableRawSumMul31 T (actualTableRawSumId31 T B) x = x := by
  refine DirectSum.induction_on x ?_ ?_ ?_
  · simp
  · intro n a
    exact (actualTableRawSumMul_unit_at31 T a).1
  · intro r s hr hs
    simp [hr,hs]

theorem actualTableRawSumMul_rightUnit31 (x : actualTableRawSum31 T A B) :
    actualTableRawSumMul31 T x (actualTableRawSumId31 T A) = x := by
  refine DirectSum.induction_on x ?_ ?_ ?_
  · simp
  · intro n a
    exact (actualTableRawSumMul_unit_at31 T a).2
  · intro r s hr hs
    simp [hr,hs]

#print axioms actualTableRawSumMul_assoc_at31
#print axioms actualTableRawSumMul_assoc31
#print axioms actualTableRawSumMul_leftUnit31
#print axioms actualTableRawSumMul_rightUnit31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
