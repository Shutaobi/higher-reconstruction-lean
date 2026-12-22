import HigherReconstruction.DiagonalDGA
import HigherReconstruction.DiagonalEnrichedLeibniz

/-! # The ground field dg algebra in the same universe as an arbitrary envelope -/
namespace HigherReconstruction.DiagonalDGA.Ground
noncomputable section
open DiagonalWeights DiagonalTower DiagonalRight DiagonalTensor DiagonalEnriched
universe u v
variable (k : Type u) [Field k] {n q t : ℤ}

def slot (n : ℤ) : Submodule k (ULift.{v} k) where
  carrier := {x | n ≠ 0 → x.down = 0}
  zero_mem' _ := rfl
  add_mem' {x y} hx hy h := by
    change x.down + y.down = 0
    rw [hx h,hy h,zero_add]
  smul_mem' a x hx h := by
    change a * x.down = 0
    rw [hx h,mul_zero]

def chain : Cochain.{u,max u v} k where
  X n := slot.{u,v} k n
  d _ := 0
  dd _ _ := rfl

def prod (e : n+q=t) :
    slot.{u,v} k n →ₗ[k] slot.{u,v} k q →ₗ[k] slot.{u,v} k t where
  toFun x := {
    toFun y := ⟨⟨x.val.down * y.val.down⟩,fun h => by
      change x.val.down * y.val.down = 0
      by_cases hn : n=0
      · rw [y.property (by omega),mul_zero]
      · rw [x.property hn,zero_mul]⟩
    map_add' y z := Subtype.ext (congrArg ULift.up (mul_add x.val.down y.val.down z.val.down))
    map_smul' c y := Subtype.ext (congrArg ULift.up (mul_left_comm x.val.down c y.val.down)) }
  map_add' x y := LinearMap.ext fun z =>
    Subtype.ext (congrArg ULift.up (add_mul x.val.down y.val.down z.val.down))
  map_smul' c x := LinearMap.ext fun y =>
    Subtype.ext (congrArg ULift.up (mul_assoc c x.val.down y.val.down))

def fieldDGA : Algebra.{u,max u v} k where
  c := chain k
  u := ⟨⟨1⟩,fun h => (h rfl).elim⟩
  m := prod k
  du := rfl
  unit x := ⟨Subtype.ext (congrArg ULift.up (one_mul x.val.down)),
    Subtype.ext (congrArg ULift.up (mul_one x.val.down))⟩
  assoc _ _ x y z :=
    Subtype.ext (congrArg ULift.up (mul_assoc x.val.down y.val.down z.val.down))
  leibniz {m r t} e x y := by
    change (0 : slot.{u,v} k (t+1)) =
      prod k (by omega) (0 : slot.{u,v} k (m+1)) y +
      twist m (prod k (by omega) x (0 : slot.{u,v} k (r+1)))
    rw [map_zero,LinearMap.zero_apply,map_zero,twist_zero,zero_add]

theorem of_degree (x : (fieldDGA.{u,v} k).c.X n) (h : n≠0) : x = 0 :=
  Subtype.ext (congrArg ULift.up (x.property h))

theorem of_zero (x : (fieldDGA.{u,v} k).c.X 0) :
    ∃ a : k, x = a • (fieldDGA.{u,v} k).u :=
  ⟨x.val.down,Subtype.ext (congrArg ULift.up (mul_one x.val.down).symm)⟩

#print axioms fieldDGA
#print axioms of_degree
#print axioms of_zero
end
end HigherReconstruction.DiagonalDGA.Ground
