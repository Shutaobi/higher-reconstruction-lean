import HigherReconstruction.HHPrimitiveSchur

/-!
# §4.4: finite simple enveloping modules really are Homₖ(S,T)

Take a simple right quotient T of V. A simple submodule S of Hom_R(V,T)
for the precomposition action of R gives the evaluation V → Homₖ(S,T).
It is onto by the preceding Schur calculation and injective by simplicity
over the full enveloping algebra. This route works for non-basic R and
does not need a restriction on its dimension or its Jacobson radical.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive
open HigherReconstruction.HHBarMap
open scoped TensorProduct

universe u
variable {k R V S T : Type u} [Field k] [Ring R] [Algebra k R]
  [AddCommGroup V] [Module k V] [Module (Env k R) V] [IsScalarTower k (Env k R) V]

/-- The index of a simple pair includes the actual finite right module
structures; their carrier types need not be one-dimensional. -/
structure SimpleRight (k R : Type u) [Field k] [Ring R] [Algebra k R] where
  carrier : Type u
  [add : AddCommGroup carrier]
  [scalar : Module k carrier]
  [right : Module Rᵐᵒᵖ carrier]
  [tower : IsScalarTower k Rᵐᵒᵖ carrier]
  [finite : FiniteDimensional k carrier]
  [simple : IsSimpleModule Rᵐᵒᵖ carrier]

attribute [instance] SimpleRight.add SimpleRight.scalar SimpleRight.right
  SimpleRight.tower SimpleRight.finite SimpleRight.simple

structure AsHom (k R V : Type u) [Field k] [Ring R] [Algebra k R] [AddCommGroup V]
    [Module k V] [Module (Env k R) V] [IsScalarTower k (Env k R) V] where
  source : SimpleRight k R
  target : SimpleRight k R
  e : V ≃ₗ[k] (source.carrier →ₗ[k] target.carrier)
  left : ∀ a v s, e ((actions k R V).left a v) s = e v (MulOpposite.op a • s)
  right : ∀ a v s, e ((actions k R V).right a v) s = MulOpposite.op a • e v s

section Precomposition
variable [Module Rᵐᵒᵖ V] [IsScalarTower k Rᵐᵒᵖ V]
  [AddCommGroup T] [Module k T] [Module Rᵐᵒᵖ T] [IsScalarTower k Rᵐᵒᵖ T]
  (h : ∀ a v, MulOpposite.op a • v = (actions k R V).right a v)

/-- The left operators are right-linear. -/
def leftOp (a : R) : V →ₗ[Rᵐᵒᵖ] V where
  toFun := (actions k R V).left a
  map_add' := map_add _
  map_smul' b x := by
    change (actions k R V).left a (b • x) = b • (actions k R V).left a x
    obtain ⟨c,rfl⟩ := MulOpposite.op_surjective b
    rw [h, h, (actions k R V).commute]

def preModule (T : Type u) [AddCommGroup T] [Module Rᵐᵒᵖ T] :
    Module Rᵐᵒᵖ (V →ₗ[Rᵐᵒᵖ] T) where
  smul b f := f.comp (leftOp h b.unop)
  one_smul f := LinearMap.ext fun v => by
    change f ((actions k R V).left 1 v) = f v
    rw [(actions k R V).oneLeft]
  mul_smul a b f := LinearMap.ext fun v => by
    change f ((actions k R V).left (a*b).unop v) =
      f ((actions k R V).left b.unop ((actions k R V).left a.unop v))
    rw [MulOpposite.unop_mul, (actions k R V).mulLeft]
  smul_zero _ := LinearMap.ext fun _ => rfl
  smul_add _ _ _ := LinearMap.ext fun _ => rfl
  add_smul a b f := LinearMap.ext fun v => by
    change f ((actions k R V).left (a+b).unop v) =
      f ((actions k R V).left a.unop v) + f ((actions k R V).left b.unop v)
    rw [MulOpposite.unop_add, map_add, LinearMap.add_apply, map_add]
  zero_smul f := LinearMap.ext fun v => by
    change f ((actions k R V).left 0 v) = 0
    rw [map_zero, LinearMap.zero_apply, map_zero]

theorem preTower : letI := preModule h T; IsScalarTower k Rᵐᵒᵖ (V →ₗ[Rᵐᵒᵖ] T) := by
  letI := preModule h T
  apply IsScalarTower.of_algebraMap_smul
  intro c f
  apply LinearMap.ext
  intro v
  change f ((actions k R V).left (algebraMap k R c) v) = c • f v
  rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply,
    (actions k R V).oneLeft, f.map_smul_of_tower]

end Precomposition

section Injectivity
variable [AddCommGroup S] [Module k S] [Module Rᵐᵒᵖ S]
    [AddCommGroup T] [Module k T] [Module Rᵐᵒᵖ T]
    (F : V →ₗ[k] S →ₗ[k] T)
    (hl : ∀ a v s, F ((actions k R V).left a v) s = F v (MulOpposite.op a • s))
    (hr : ∀ a v s, F ((actions k R V).right a v) s = MulOpposite.op a • F v s)

/-- Invariance under pure tensors suffices for invariance under the
entire enveloping algebra; no simple-side comparison is presupposed. -/
def stableKer : Submodule (Env k R) V where
  carrier := {x | F x = 0}
  zero_mem' := map_zero _
  add_mem' := fun {x y} hx hy => by
    change F x = 0 at hx
    change F y = 0 at hy
    change F (x+y) = 0
    rw [map_add, hx, hy, add_zero]
  smul_mem' c v hv := by
    change F v = 0 at hv
    change F (c • v) = 0
    induction c using TensorProduct.induction_on with
    | zero => exact (congrArg F (zero_smul (Env k R) v)).trans (map_zero F)
    | add x y hx hy => rw [add_smul, map_add, hx, hy, add_zero]
    | tmul a b =>
      have t : (a ⊗ₜ[k] b) = rightIncl k R b * leftIncl k R a := by
        change _ = ((1:R) ⊗ₜ[k] b) * (a ⊗ₜ[k] (1:Rᵐᵒᵖ))
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      rw [t, mul_smul]
      apply LinearMap.ext
      intro s
      change F ((actions k R V).right b.unop ((actions k R V).left a v)) s = 0
      rw [hr, hl, hv, LinearMap.zero_apply, smul_zero]

include hl hr in
theorem inj_of_intertwiner [IsSimpleModule (Env k R) V] (nz : F ≠ 0) : Function.Injective F := by
  have bot : stableKer F hl hr = ⊥ := by
    apply (eq_bot_or_eq_top _).resolve_right
    intro all
    exact nz (LinearMap.ext fun x => show x ∈ stableKer F hl hr from all.symm ▸ Submodule.mem_top)
  apply LinearMap.ker_eq_bot.mp
  ext v
  change v ∈ stableKer F hl hr ↔ v = 0
  rw [bot]
  exact Iff.rfl
end Injectivity

/-- Direct classification of the finite-dimensional simple coefficients
needed for the composition series. The source is a simple submodule
of right-linear maps to a simple right quotient. -/
theorem simple_as_Hom (k R V : Type u) [Field k] [Ring R] [Algebra k R] [AddCommGroup V]
    [Module k V] [Module (Env k R) V] [IsScalarTower k (Env k R) V]
    [FiniteDimensional k V] [IsSimpleModule (Env k R) V] (eig : EigenInput k) :
    Nonempty (AsHom k R V) := by
  letI : Nontrivial V := IsSimpleModule.nontrivial (Env k R) V
  letI : Module Rᵐᵒᵖ V := Module.compHom V (rightIncl k R).toRingHom
  letI : IsScalarTower k Rᵐᵒᵖ V := IsScalarTower.of_algebraMap_smul fun c v => by
    change (rightIncl k R (algebraMap k Rᵐᵒᵖ c)) • v = c • v
    rw [AlgHom.commutes, IsScalarTower.algebraMap_smul]
  have h : ∀ a v, MulOpposite.op a • v = (actions k R V).right a v := fun _ _ => rfl
  obtain ⟨U,hU⟩ := simple_quotient k Rᵐᵒᵖ V
  let T := V ⧸ U
  letI : IsSimpleModule Rᵐᵒᵖ T := hU
  letI : Nontrivial T := IsSimpleModule.nontrivial Rᵐᵒᵖ T
  let L := V →ₗ[Rᵐᵒᵖ] T
  letI : Module Rᵐᵒᵖ L := preModule h T
  letI : IsScalarTower k Rᵐᵒᵖ L := preTower (T := T) h
  letI : FiniteDimensional k L := finite_Hom
  have nz : (U.mkQ : L) ≠ 0 := by
    intro e
    obtain ⟨t,ht⟩ := exists_ne (0:T)
    obtain ⟨v,hv⟩ := U.mkQ_surjective t
    exact ht (hv.symm.trans (LinearMap.congr_fun e v))
  letI : Nontrivial L := ⟨⟨U.mkQ, 0, nz⟩⟩
  obtain ⟨S,hS⟩ := simple_submodule k Rᵐᵒᵖ L
  letI : IsSimpleModule Rᵐᵒᵖ S := hS
  letI : FiniteDimensional k S :=
    FiniteDimensional.of_injective (S.subtype.restrictScalars k) S.injective_subtype
  let j : S →ₗ[k] (V →ₗ[Rᵐᵒᵖ] T) := S.subtype.restrictScalars k
  let F := evaluation j
  have hl : ∀ a v s, F ((actions k R V).left a v) s = F v (MulOpposite.op a • s) :=
    fun _ _ _ => rfl
  have hr : ∀ a v s, F ((actions k R V).right a v) s = MulOpposite.op a • F v s :=
    fun a v s => map_smul (j s) (MulOpposite.op a) v
  have nonzero : F ≠ 0 := by
    intro e
    letI := IsSimpleModule.nontrivial Rᵐᵒᵖ S
    obtain ⟨s,hs⟩ := exists_ne (0:S)
    exact hs (Subtype.ext (LinearMap.ext fun v =>
      LinearMap.congr_fun (LinearMap.congr_fun e v) s))
  have bij : Function.Bijective F :=
    ⟨inj_of_intertwiner F hl hr nonzero, evaluation_surjective eig j S.injective_subtype⟩
  exact ⟨⟨⟨S⟩, ⟨T⟩, LinearEquiv.ofBijective F bij, hl, hr⟩⟩

#print axioms preTower
#print axioms inj_of_intertwiner
#print axioms simple_as_Hom
end HigherReconstruction.HHPrimitive

