import HigherReconstruction.PeifferNodeLine
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! # The two-chart restriction map over the polynomial base
The same Čech differential, now linear over the cone rather than only k.
-/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
universe u
variable (k : Type u) [Field k]

set_option synthInstance.maxHeartbeats 60000
set_option maxHeartbeats 650000

def UPart : Submodule (cone k) (Laurent k) where
  carrier := { x | (x : Weight →₀ k) ∈ L k }
  zero_mem' := (L k).zero_mem
  add_mem' hx hy := (L k).add_mem hx hy
  smul_mem' r _ hx := (chartU k).mul_mem (show r.val ∈ chartU k from r.property.1) hx

def WPart (j : ℤ) : Submodule (cone k) (Laurent k) where
  carrier := { x | (x : Weight →₀ k) ∈ R k j }
  zero_mem' := (R k j).zero_mem
  add_mem' hx hy := (R k j).add_mem hx hy
  smul_mem' r x hx := by
    change mul k r.val x ∈ R k j
    rw [mul_sum]
    refine Submodule.sum_mem _ (fun p hp => Submodule.sum_mem _ (fun q hq => ?_))
    apply Finsupp.single_mem_supported
    have h : (r.val : Weight →₀ k) ∈ R k 0 := r.property.2
    have a : p.2.2 ≤ 2*(p.2.1:ℤ)+0 := (Finsupp.mem_supported k _).mp h hp
    have b : q.2.2 ≤ 2*(q.2.1:ℤ)+j := (Finsupp.mem_supported k _).mp
      (show (x : Weight →₀ k) ∈ R k j from hx) hq
    change p.2.2+q.2.2 ≤ 2*((p.2.1+q.2.1:ℕ):ℤ)+j
    omega

scoped instance UModule : Module (cone k) (UPart k) := Submodule.module _
scoped instance WModule (j : ℤ) : Module (cone k) (WPart k j) := Submodule.module _

abbrev Pair (j : ℤ) := ↥(UPart k) × ↥(WPart k j)

def delta (j : ℤ) : Pair k j →ₗ[cone k] Laurent k where
  toFun x := x.1.val-x.2.val
  map_add' x y := by
    change x.1.val+y.1.val-(x.2.val+y.2.val) = x.1.val-x.2.val+(y.1.val-y.2.val)
    abel
  map_smul' r x := (smul_sub r x.1.val x.2.val).symm

theorem onto (j : ℤ) (h : -1 ≤ j) : Function.Surjective (delta k j) := by
  intro x
  obtain ⟨⟨a,b⟩,e⟩ := (exact_iff k j).mpr h x
  exact ⟨(⟨a.val,a.property⟩,⟨b.val,b.property⟩),e⟩

theorem overlap_both {x : Laurent k} {j : ℤ} :
    (x : Weight →₀ k) ∈ Common k j ↔ x ∈ UPart k ∧ x ∈ WPart k j := by
  rw [Common,Finsupp.supported_inter]
  rfl

def glue0 : cone k →ₗ[cone k] Pair k 0 where
  toFun x := (⟨x.val,x.property.1⟩,⟨x.val,x.property.2⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def glue1 : line k →ₗ[cone k] Pair k 1 where
  toFun x := (⟨x.val,((overlap_both k (x:=x.val) (j:=1)).mp x.property).1⟩,
    ⟨x.val,((overlap_both k (x:=x.val) (j:=1)).mp x.property).2⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem glue0_inj : Function.Injective (glue0 k) :=
  fun _ _ h => Subtype.ext (congrArg (fun z : Pair k 0 => z.1.val) h)

theorem glue1_inj : Function.Injective (glue1 k) :=
  fun _ _ h => Subtype.ext (congrArg (fun z : Pair k 1 => z.1.val) h)

theorem exact0 : Function.Exact (glue0 k) (delta k 0) := by
  rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  constructor
  · intro h
    change a-b=0 at h
    obtain rfl := sub_eq_zero.mp h
    exact ⟨⟨a,ha,hb⟩,rfl⟩
  · rintro ⟨x,e⟩
    rw [←e]
    exact sub_self x.val

theorem exact1 : Function.Exact (glue1 k) (delta k 1) := by
  rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  constructor
  · intro h
    change a-b=0 at h
    obtain rfl := sub_eq_zero.mp h
    exact ⟨⟨a,(overlap_both k (x:=a) (j:=1)).mpr ⟨ha,hb⟩⟩,rfl⟩
  · rintro ⟨x,e⟩
    rw [←e]
    exact sub_self x.val

#print axioms exact0
#print axioms exact1
#print axioms onto
end HigherReconstruction.ResidueDual.Node.Cech

