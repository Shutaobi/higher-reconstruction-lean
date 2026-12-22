import HigherReconstruction.DiagonalMoritaTable

/-!
A specific degree-minus-one primitive of the identity contracts the
actual incoming arrow complex in the same lawful dg table. In particular,
two primitives for a fixed labelled object differ by an explicit boundary.
This is not a choice of primitives for every object of a quotient, nor
does the local boundary itself establish a comparison functor.
-/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
universe u v w
variable {k : Type u} [Field k] {O : Type w} (T : Table.{u,v,w} k O)
variable {a b : O}

/-- The contraction identity on the same Hom in every homogeneous degree.
The index p+1 avoids using a transport out of the target differential. -/
theorem targetUnitPrimitive_left_identity31 (h : (T.hom b b).X (-1))
    (dh : (T.hom b b).d (-1) h = T.id b)
    (p : ℤ) (x : (T.hom a b).X (p+1)) :
    (T.hom a b).d p (T.m (a:=a) (b:=b) (c:=b)
      (show (-1:ℤ)+(p+1)=p by omega) h x) =
      x - T.m (a:=a) (b:=b) (c:=b) (show (-1:ℤ)+((p+1)+1)=p+1 by omega)
        h ((T.hom a b).d (p+1) x) := by
  let z := T.m (a:=a) (b:=b) (c:=b) (show (-1:ℤ)+((p+1)+1)=p+1 by omega)
    h ((T.hom a b).d (p+1) x)
  calc
    _ = T.m (a:=a) (b:=b) (c:=b) (zero_add (p+1))
          ((T.hom b b).d (-1) h) x + Characteristic.Upper.DiagonalWeights.twist (-1) z :=
      T.leibniz (a:=a) (b:=b) (c:=b) (show (-1:ℤ)+(p+1)=p by omega) h x
    _ = _ := by
      change _ = x - z
      rw [dh, (T.unit (a:=a) (b:=b) x).1]
      have hz : Characteristic.Upper.DiagonalWeights.twist (-1) z = -z := by
        simp [Characteristic.Upper.DiagonalWeights.twist]
      rw [hz, sub_eq_add_neg]

theorem targetUnitPrimitive_left_boundary31 (h : (T.hom b b).X (-1))
    (dh : (T.hom b b).d (-1) h = T.id b) (p : ℤ)
    (x : (T.hom a b).X (p+1)) (dx : (T.hom a b).d (p+1) x = 0) :
    (T.hom a b).d p (T.m (a:=a) (b:=b) (c:=b)
      (show (-1:ℤ)+(p+1)=p by omega) h x) = x := by
  rw [targetUnitPrimitive_left_identity31 T h dh, dx, map_zero, sub_zero]

/-- If the exact same object has two identity primitives h and h', then
h-h' is the boundary of h' composed with h-h'. This is an explicit
degree-minus-two witness, not a consequence asserted at H⁰ alone. -/
theorem targetUnitPrimitive_choice_boundary31 (h h' : (T.hom b b).X (-1))
    (dh : (T.hom b b).d (-1) h = T.id b)
    (dh' : (T.hom b b).d (-1) h' = T.id b) :
    (T.hom b b).d (-2) (T.m (a:=b) (b:=b) (c:=b)
      (show (-1:ℤ)+(-1) = (-2) by decide) h' (h-h')) = h-h' := by
  have dx : (T.hom b b).d (-1) (h-h') = 0 := by
    rw [map_sub, dh, dh', sub_self]
  exact targetUnitPrimitive_left_boundary31 T h' dh' (-2) (h-h') dx

#print axioms targetUnitPrimitive_left_identity31
#print axioms targetUnitPrimitive_left_boundary31
#print axioms targetUnitPrimitive_choice_boundary31
end HigherReconstruction.PointRecovery.Morita
end
