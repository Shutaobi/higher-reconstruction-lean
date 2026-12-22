import HigherReconstruction.HHBarCharGaugeContract

/-! Actual complexes for a twisted free rank-one right module and
its augmented bar, with finite-support grading in each term. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


namespace Gauge
variable {D : RawDG k g} {x y : L k A} {s : ℤ}
set_option maxHeartbeats 800000

variable {W : Prism.Odd D} {E : StrictUnit D} {t : k}

open DiagonalTower
variable (W : Prism.Odd D) (t : k)

def coord (k : Type*) [Field k] (g : A → ℤ) (n : ℤ) : Submodule k (L k A) :=
  Finsupp.supported k k {i : A | g i = n-1}

theorem in_coord {a : L k A} : a ∈ coord k g p ↔ Grade g (p-1) a :=
  Finsupp.mem_supported k _

theorem horizontal {a : L k A} (ha : a ∈ coord k g p) :
    twisted W t a ∈ coord k g (p+1) := by
  refine Submodule.add_mem _ (in_coord.mpr ?_) (Submodule.smul_mem _ _ (in_coord.mpr ?_))
  · rw [show p+1-1=p-1+1 by omega]; exact graded_d D (in_coord.mp ha)
  · rw [show p+1-1=0+(p-1)+1 by omega]; exact graded_mul D W.grade (in_coord.mp ha)

theorem horizontal_bar {v : V k A} (h : v ∈ piece k g p) :
    twistedBar W t v ∈ piece k g (p+1) :=
  Submodule.add_mem _ ((bar D).d p ⟨v,h⟩).property
    (Submodule.smul_mem _ _ (first_grade D (p:=1) W.grade h (add_comm _ _)))

theorem project_twist {v : V k A} (h : v ∈ AtLeast k A 2) :
    aug D (twistedBar W t v) = twisted W t (aug D v) := by
  rw [twistedBar,map_add,map_smul,aug_d,(aug_compatible D W.x v h).1,theta_zero];rfl

variable [CharZero k]

theorem twisting_sq (a : L k A) : twisted W t (twisted W t a) = 0 := by
  rw [twisted,twisted,map_add,map_smul,D.sq,zero_add,leibniz,W.closed,map_zero,
    LinearMap.zero_apply,zero_add,theta_grade 1 W.grade,zero_add,one_mul,sign_one,
    neg_one_smul,map_neg,LinearMap.neg_apply,map_add,map_smul,←D.assoc,W.square,
    map_zero,LinearMap.zero_apply,smul_zero,add_zero,smul_neg,neg_add_cancel]

theorem twisting_bar_sq {v : V k A} (h : v ∈ AtLeast k A 2) :
    twistedBar W t (twistedBar W t v) = 0 := by
  rw [twistedBar,twistedBar,map_add,map_smul,bd_sq,zero_add,bd_left _ _ h,W.closed,left_zero,
    zero_add,theta_grade 1 W.grade,zero_add,one_mul,sign_one,neg_one_smul,left_neg,
    map_add,map_smul,left_comp,W.square,left_zero,smul_zero,add_zero,smul_neg,neg_add_cancel]

def regular : Cochain.{_,_} k where
  X p := coord k g p
  d p := ((D.d + t • D.mul W.x).comp (coord k g p).subtype).codRestrict (coord k g (p+1))
    (fun x => horizontal W t x.property)
  dd _ a := Subtype.ext (twisting_sq W t a.val)

def resolution : Cochain.{_,_} k where
  X p := piece k g p
  d p := ((bd D + t • left D W.x).comp (piece k g p).subtype).codRestrict (piece k g (p+1))
    (fun x => horizontal_bar W t x.property)
  dd _ v := Subtype.ext (twisting_bar_sq W t v.property.1)

def projection : Chain (resolution W t) (regular W t) where
  app p := ((aug D).comp (piece k g p).subtype).codRestrict (coord k g p)
    (fun v => in_coord.mpr (aug_grade D v.property))
  comm _ v := Subtype.ext (project_twist W t v.property.1).symm

#print axioms projection
#print axioms twisting_bar_sq
#print axioms twisting_sq
end Gauge
end HigherReconstruction.Characteristic.DiagonalBar
