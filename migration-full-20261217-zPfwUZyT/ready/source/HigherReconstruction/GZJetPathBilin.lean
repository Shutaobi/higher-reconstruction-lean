
import HigherReconstruction.GZJetHZero
import HigherReconstruction.GZSandwichBoundaryWord
import HigherReconstruction.GJQuot
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor Jacobi
open CompletedPathProduct (sumCuts sumCuts_add sumCuts_mul_left sumCuts_mul_right)
open scoped Classical
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}

theorem val_full_zero (v : I) (s : List J) : full q (0 : q.Path → k) v s = 0 := by
  unfold full
  split <;> rfl

theorem val_full_add (x y : q.Path → k) (v : I) (s : List J) :
    full q (x+y) v s = full q x v s + full q y v s := by
  unfold full
  split <;> simp_all

theorem val_full_smul (c : k) (x : q.Path → k) (v : I) (s : List J) :
    full q (c • x) v s = c * full q x v s := by
  unfold full
  split <;> simp_all [Pi.smul_apply,smul_eq_mul]

def coeffMultiply : (q.Path → k) →ₗ[k] (q.Path → k) →ₗ[k] (q.Path → k) where
  toFun x := {
    toFun := prod x
    map_add' y z := by
      funext p
      simp only [prod,CompletedPathProduct.mul,Pi.add_apply,val_full_add,mul_add,sumCuts_add]
    map_smul' c y := by
      funext p
      simp only [prod,CompletedPathProduct.mul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,val_full_smul,← sumCuts_mul_left]
      apply CompletedPathProduct.sumCuts_congr; intros; ring }
  map_add' x y := by
    apply LinearMap.ext; intro z; funext p
    change prod (x+y) z p = prod x z p + prod y z p
    simp only [prod,CompletedPathProduct.mul,val_full_add,add_mul,sumCuts_add]
  map_smul' c x := by
    apply LinearMap.ext; intro y; funext p
    change prod (c • x) y p = c * prod x y p
    simp only [prod,CompletedPathProduct.mul,val_full_smul,mul_assoc,sumCuts_mul_left]

theorem coeff_unit_left (x : q.Path → k) : prod (chart.values unit) x = x := by
  let d := chart.values.symm x
  have h := congrArg chart.values (unit_left d)
  funext p
  have e := product_eq unit d p
  rw [h,LinearEquiv.apply_symm_apply] at e
  exact e.symm

theorem coeff_unit_right (x : q.Path → k) : prod x (chart.values unit) = x := by
  let d := chart.values.symm x
  have h := congrArg chart.values (unit_right d)
  funext p
  have e := product_eq d unit p
  rw [h,LinearEquiv.apply_symm_apply] at e
  exact e.symm

abbrev ZeroArray (k : Type u) [Field k] (q : GradedQuiver I J) := PathDegree q 0 → k

theorem extend_homogeneous (n : ℤ) (x : PathDegree q n → k) :
    homogeneous n (extendLinear n x) := fun _ hp => dif_neg hp

@[simp] theorem project_extend (n : ℤ) (x : PathDegree q n → k) :
    degreeProjection n (extendLinear n x) = x :=
  funext fun p => dif_pos p.property

theorem extend_project (n : ℤ) {x : q.Path → k} (h : homogeneous n x) :
    extendLinear n (degreeProjection n x) = x := by
  funext p
  change (if hh : degree I J q p = n then x p else 0) = x p
  by_cases hp : degree I J q p = n <;> simp [hp,h p]

theorem unit_zero : homogeneous 0 (chart.values (unit (k:=k) (q:=q))) := by
  intro p h
  rw [unit,LinearEquiv.apply_symm_apply]
  exact if_neg (fun hp => h (show degree I J q p = 0 by unfold degree; rw [hp]; rfl))

def zeroMul (x y : ZeroArray k q) : ZeroArray k q :=
  degreeProjection 0 (prod (extendLinear 0 x) (extendLinear 0 y))

theorem extend_mul (x y : ZeroArray k q) :
    extendLinear 0 (zeroMul x y) = prod (extendLinear 0 x) (extendLinear 0 y) := by
  apply extend_project
  simpa using prod_homogeneous (extend_homogeneous 0 x) (extend_homogeneous 0 y)

def zeroBilin : Bilin k (ZeroArray k q) where
  one := degreeProjection 0 (chart.values unit)
  mul := {
    toFun := fun x => (degreeProjection 0).comp ((coeffMultiply (extendLinear 0 x)).comp (extendLinear 0))
    map_add' x y := by
      apply LinearMap.ext; intro z
      change zeroMul (x+y) z = zeroMul x z + zeroMul y z
      unfold zeroMul
      rw [map_add,show prod (extendLinear 0 x + extendLinear 0 y) (extendLinear 0 z) =
        prod (extendLinear 0 x) (extendLinear 0 z) + prod (extendLinear 0 y) (extendLinear 0 z) from
        LinearMap.congr_fun (map_add coeffMultiply _ _) _,map_add]
    map_smul' c x := by
      apply LinearMap.ext; intro y
      change zeroMul (c • x) y = c • zeroMul x y
      unfold zeroMul
      rw [map_smul,show prod (c • extendLinear 0 x) (extendLinear 0 y) =
        c • prod (extendLinear 0 x) (extendLinear 0 y) from LinearMap.congr_fun (map_smul coeffMultiply c _) _,map_smul] }
  left x := by
    change zeroMul (degreeProjection 0 (chart.values unit)) x = x
    rw [zeroMul,extend_project 0 unit_zero,coeff_unit_left,project_extend]
  right x := by
    change zeroMul x (degreeProjection 0 (chart.values unit)) = x
    rw [zeroMul,extend_project 0 unit_zero,coeff_unit_right,project_extend]
  assoc x y z := by
    change zeroMul (zeroMul x y) z = zeroMul x (zeroMul y z)
    unfold zeroMul
    change degreeProjection 0 (prod (extendLinear 0 (zeroMul x y)) (extendLinear 0 z)) =
      degreeProjection 0 (prod (extendLinear 0 x) (extendLinear 0 (zeroMul y z)))
    rw [extend_mul,extend_mul,prod_assoc]

#print axioms coeffMultiply
#print axioms zeroBilin
end HigherReconstruction.PCDual.GZ.Literal

