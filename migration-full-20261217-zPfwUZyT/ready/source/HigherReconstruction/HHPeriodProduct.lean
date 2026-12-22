import HigherReconstruction.HHPeriodEnd

/-!
# Products in dg cohomology, in cycle coordinates

For both positive and negative degrees, the product of two classes
can be evaluated on any representatives. The sign in the primitive for
a boundary in the second slot is essential in odd degrees.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z

open HHPrimitive.COS HHBarMap.DGSide BarCoderivation
variable {k : Type u} [Field k] {A B T : AlgebraDG k}
  {i j l : ℤ}

theorem cls_eq (x y : Cy A i) :
    cls A i x = cls A i y ↔ ∃ z ∈ A.W (i-1), A.d z = x.val - y.val := by
  rw [← sub_eq_zero,← map_sub]
  exact At.zero_iff _

theorem product_congr {x x' : Cy A i} {y y' : Cy A j} (e : i+j=l)
    (p : cls A i x = cls A i x') (q : cls A j y = cls A j y') :
    cls A l (product x y e) = cls A l (product x' y' e) := by
  obtain ⟨a,ha,da⟩ := (cls_eq _ _).mp p
  obtain ⟨b,hb,db⟩ := (cls_eq _ _).mp q
  apply (cls_eq _ _).mpr
  have hx : x'.val ∈ A.W i := x'.property.1
  have hy : y.val ∈ A.W j := y.property.1
  have dx : A.d x'.val = 0 := x'.property.2
  have dy : A.d y.val = 0 := y.property.2
  refine ⟨a*y.val + koszulSign k i • (x'.val*b),Submodule.add_mem _ ?_ ?_,?_⟩
  · rw [show l-1 = i-1+j by omega]
    exact A.valid.product ha hy
  · rw [show l-1 = i+(j-1) by omega]
    exact Submodule.smul_mem _ _ (A.valid.product hx hb)
  · have s : koszulSign k i * koszulSign k i = 1 := by
      unfold koszulSign
      split <;> simp
    change A.d _ = x.val*y.val - x'.val*y'.val
    rw [map_add,map_smul,A.valid.leibniz ha,A.valid.leibniz hx,dx,dy,zero_mul,mul_zero,
      smul_zero,add_zero,zero_add,smul_smul,s,one_smul,da,db,sub_mul,mul_sub,sub_add_sub_cancel]

theorem product_map (f : StrictDG A.W A.d B.W B.d) (x : Cy A i) (y : Cy A j) (e : i+j=l) :
    f.onH l (cls A l (product x y e)) =
      cls B l (product (A:=B) (f.cycles i x) (f.cycles j y) e) := by
  change cls B l (f.cycles l _) = _
  exact congrArg (cls B l) (Subtype.ext (map_mul f.alg _ _))

theorem one_map (f : StrictDG A.W A.d B.W B.d) :
    f.onH 0 (cls A 0 (unitCy A)) = cls B 0 (unitCy B) := by
  change cls B 0 (f.cycles 0 _) = _
  exact congrArg (cls B 0) (Subtype.ext (map_one f.alg))


end HigherReconstruction.Periodic
