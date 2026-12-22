import HigherReconstruction.PeifferKoszulPoint

/-! # A simple over the formal axis is its actual residue representation
No algebraic closure or choice of labels is used. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.AxisSimple
open PowerSeries MulOpposite
universe u
variable {k A V U : Type u} [Field k] [Ring A] [Algebra k A]
  [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
  [AddCommGroup U] [Module k U] [Module A U] [IsScalarTower k A U]
  (θ : A ≃ₐ[k] O k)

def res (a : A) : k := constantCoeff (θ a)
variable [IsSimpleModule A V]

omit [Module k V] [IsScalarTower k A V] in
theorem cyclic (v : V) (nz : v ≠ 0) (x : V) : ∃ a : A, a • v = x := by
  let f : A →ₗ[A] V :=
    { toFun := fun a => a • v
      map_add' := fun a b => add_smul a b v
      map_smul' := fun a b => mul_smul a b v }
  suffices h : LinearMap.range f = ⊤ from LinearMap.range_eq_top.mp h x
  apply (eq_bot_or_eq_top _).resolve_left
  intro e
  have z := (Submodule.eq_bot_iff _).mp e (f 1) (LinearMap.mem_range_self f 1)
  exact nz ((one_smul A v).symm.trans z)

omit [Module k V] [IsScalarTower k A V] in
theorem killed (a : A) (h : res θ a = 0) (x : V) : a • x = 0 := by
  by_contra e
  obtain ⟨b,hb⟩ := cyclic (A:=A) (a • x) e x
  have unit : IsUnit (θ (1-b*a)) := by
    apply SeriesRing.unit_of_head
    rw [map_sub,map_one,map_mul,map_sub,map_one,map_mul,show constantCoeff (θ a) = 0 from h,
      mul_zero,sub_zero]
    exact isUnit_one
  obtain ⟨c,hc⟩ := unit.exists_left_inv
  have g : θ.symm c * (1-b*a) = 1 := θ.injective (by rw [map_mul,θ.apply_symm_apply,hc,map_one])
  have bad : x=0 := by
    calc
      _ = (1 : A) • x := (one_smul _ _).symm
      _ = _ := by rw [←g,mul_smul,sub_smul,one_smul,mul_smul,hb,sub_self,smul_zero]
  exact e (by rw [bad,smul_zero])

theorem scalar (a : A) (x : V) : a • x = res θ a • x := by
  have h : res θ (a - algebraMap k A (res θ a)) = 0 := by
    rw [res,map_sub,θ.commutes,map_sub]
    exact sub_eq_zero.mpr (constantCoeff_C _).symm
  have g := killed θ _ h x
  rw [sub_smul,IsScalarTower.algebraMap_smul] at g
  exact sub_eq_zero.mp g

include θ in
theorem rank_one (V : Type u) [AddCommGroup V] [Module k V] [Module A V]
    [IsScalarTower k A V] [IsSimpleModule A V] :
    ∃ v : V, v ≠ 0 ∧ ∀ x : V, ∃ c : k, c • v = x := by
  letI := IsSimpleModule.nontrivial A V
  obtain ⟨v,nz⟩ := exists_ne (0:V)
  refine ⟨v,nz,fun x => ?_⟩
  obtain ⟨a,e⟩ := cyclic (A:=A) v nz x
  exact ⟨res θ a,(scalar θ a v).symm.trans e⟩

def line (V : Type u) [AddCommGroup V] [Module k V] [Module A V]
    [IsScalarTower k A V] [IsSimpleModule A V] : k ≃ₗ[k] V := by
  let v := (rank_one θ V).choose
  have nv : v ≠ 0 := (rank_one θ V).choose_spec.1
  refine LinearEquiv.ofBijective (LinearMap.toSpanSingleton k V v)
    ⟨?_,(rank_one θ V).choose_spec.2⟩
  intro x y e
  exact sub_eq_zero.mp ((smul_eq_zero.mp (show (x-y) • v = 0 from
    (sub_smul x y v).trans (sub_eq_zero.mpr e))).resolve_right nv)

variable [IsSimpleModule A U]
def iso (V U : Type u) [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
    [IsSimpleModule A V] [AddCommGroup U] [Module k U] [Module A U] [IsScalarTower k A U]
    [IsSimpleModule A U] : V ≃ₗ[A] U :=
  let e := (line θ V).symm.trans (line θ U)
  { e.toAddEquiv with
    map_smul' := fun a v => show e (a • v) = a • e v by
      rw [scalar θ a v,scalar θ a (e v),map_smul] }

variable {R : Type u} [Ring R] [Algebra k R]
def right (φ : R ≃ₐ[k] O k) : Rᵐᵒᵖ ≃ₐ[k] O k where
  toFun a := φ (unop a)
  invFun c := op (φ.symm c)
  left_inv a := (congrArg op (φ.symm_apply_apply (unop a))).trans (op_unop a)
  right_inv c := φ.apply_symm_apply c
  map_mul' a b := by rw [unop_mul,map_mul,mul_comm]
  map_add' a b := by rw [unop_add,map_add]
  commutes' c := φ.commutes c

#print axioms scalar
#print axioms iso
end HigherReconstruction.ResidueDual.Node.AxisSimple
