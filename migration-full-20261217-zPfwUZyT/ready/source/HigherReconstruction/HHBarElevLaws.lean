import HigherReconstruction.HHBarElevPresented
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
variable {k A B C : Type*} [Field k]
    {d : Bool} {g : A → ℤ} {h : B → ℤ} {p q i n : ℤ}

open DiagonalDGA DiagonalWeights
namespace Presented
variable {B : DiagonalDGA.Algebra k} {m : List A → Letters k A}
    (E : Presented B g m)
include E

theorem sq (x : Letters k A) : unary m (unary m x) = 0 := by
  refine E.through x (fun x => unary m (unary m x) = 0) ?_ ?_ ?_ ?_
  · simp
  · intro u v hu hv
    simp only [map_add,hu,hv,zero_add]
  · intro a u hu
    simp only [map_smul,hu,smul_zero]
  · intro n v
    rw [E.diff_code,E.diff_code,B.c.dd,map_zero]

theorem assoc (x y z : Letters k A) :
    prod g m (prod g m x y) z = prod g m x (prod g m y z) := by
  let T := prod g m
  refine E.through x (fun v => T (T v y) z = T v (T y z)) ?_ ?_ ?_ ?_
  · simp
  · intro u v hu hv
    simp only [map_add,LinearMap.add_apply,hu,hv]
  · intro a u hu
    simp only [map_smul,LinearMap.smul_apply,hu]
  intro p x
  refine E.through y (fun v => T (T (E.code p x) v) z = T (E.code p x) (T v z)) ?_ ?_ ?_ ?_
  · simp
  · intro u v hu hv
    simp only [map_add,LinearMap.add_apply,hu,hv]
  · intro a u hu
    simp only [map_smul,LinearMap.smul_apply,hu]
  intro q y
  refine E.through z (fun v => T (T (E.code p x) (E.code q y)) v =
    T (E.code p x) (T (E.code q y) v)) ?_ ?_ ?_ ?_
  · simp
  · intro u v hu hv
    simp only [map_add,hu,hv]
  · intro a u hu
    simp only [map_smul,hu]
  intro r z
  unfold T
  rw [E.prod_code rfl,E.prod_code rfl,E.prod_code rfl,
    E.prod_code (show p+(q+r)=p+q+r by omega), B.assoc]

theorem leibniz (x : B.c.X p) (y : Letters k A) :
    unary m (prod g m (E.code p x) y) =
      prod g m (unary m (E.code p x)) y +
        koszulSign k p • prod g m (E.code p x) (unary m y) := by
  let T := prod g m
  let X := E.code p x
  refine E.through y (fun v => unary m (T X v) =
    T (unary m X) v + koszulSign k p • T X (unary m v)) ?_ ?_ ?_ ?_
  · simp
  · intro u v hu hv
    simp only [map_add,hu,hv,smul_add]
    abel
  · intro a u hu
    simp only [map_smul,hu,smul_add,smul_comm a (koszulSign k p)]
  intro q y
  unfold X T
  rw [E.prod_code rfl,E.diff_code,E.diff_code,E.diff_code,
    E.prod_code (show p+1+q=p+q+1 by omega),E.prod_code (show p+(q+1)=p+q+1 by omega),
    B.leibniz,map_add]
  unfold DiagonalWeights.twist koszulSign
  split <;> simp

end Presented
#print axioms Presented.assoc
#print axioms Presented.leibniz
end HigherReconstruction.Characteristic.Unfold
