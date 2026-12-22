import HigherReconstruction.DiagonalBRTVAdmitShift

/-! An integral shift of the target object converts the actual
degree-n Hom (and no other Hom) to an ordinary Hom. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
universe u v w
variable {k : Type u} [Field k] {S : Type w}
variable (L : Table.{u,v,w} k S) {A V B : S} {n : ℤ}

def shiftPostClassEquiv31 (a : L.Hom V B n) (b : L.Hom B V (-n))
    (ha : L.comp (neg_add_cancel n) b a = L.ident V)
    (hb : L.comp (add_neg_cancel n) a b = L.ident B) :
    L.Hom A V 0 ≃ L.Hom A B n where
  toFun x := L.comp (add_zero n) a x
  invFun x := L.comp (neg_add_cancel n) b x
  left_inv x := by
    calc
      _ = L.comp (zero_add (0:ℤ)) (L.comp (neg_add_cancel n) b a) x :=
        (L.reassocH (neg_add_cancel n) (zero_add (0:ℤ)) (add_zero n) (neg_add_cancel n) b a x).symm
      _ = x := by rw [ha]; exact (unitH x).1
  right_inv x := by
    calc
      _ = L.comp (zero_add n) (L.comp (add_neg_cancel n) a b) x :=
        (L.reassocH (add_neg_cancel n) (zero_add n) (neg_add_cancel n) (add_zero n) a b x).symm
      _ = x := by rw [hb]; exact (unitH x).1

#print axioms shiftPostClassEquiv31
end HigherReconstruction.PointRecovery.Morita.Table
end
