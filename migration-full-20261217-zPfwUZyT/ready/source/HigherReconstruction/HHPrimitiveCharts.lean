import HigherReconstruction.HHPrimitiveCentral

/-!
# §4: adapting both Hom spaces to the actual evaluation image

Surjectivity of precomposition modulo the image of evaluation, together
with equality of the total multiplicities, is enough. We don't assume
the existence of a family of Block matrices in suitable coordinates.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive
open Module HigherReconstruction.Spine.Critical

universe u
variable {k U W Z : Type u} [Field k]
  [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W]
  [AddCommGroup Z] [Module k Z]

private theorem split_surj (f : U →ₗ[k] Z) (onto : Function.Surjective f) :
    ∃ e : (LinearMap.ker f × Z) ≃ₗ[k] U, ∀ x, f (e x) = x.2 := by
  obtain ⟨g,hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have right (z : Z) : f (g z) = z := LinearMap.congr_fun hg z
  let K := LinearMap.ker f
  let L := K.subtype.coprod g
  have eq (x : K × Z) : f (L x) = x.2 := by
    change f (x.1.val + g x.2) = x.2
    rw [map_add, LinearMap.mem_ker.mp x.1.property,right,zero_add]
  have inj : Function.Injective L := by
    intro x y h
    have h₂ := (eq x).symm.trans ((congrArg f h).trans (eq y))
    apply Prod.ext _ h₂
    apply Subtype.ext
    change x.1.val + g x.2 = y.1.val + g y.2 at h
    rw [h₂] at h
    exact add_right_cancel h
  have surj : Function.Surjective L := by
    intro x
    have hx : x - g (f x) ∈ K := LinearMap.mem_ker.mpr (by rw [map_sub,right,sub_self])
    exact ⟨(⟨_,hx⟩,f x),sub_add_cancel x (g (f x))⟩
  exact ⟨LinearEquiv.ofBijective L ⟨inj,surj⟩,eq⟩

/-- X corresponds to the action on Hom into a simple, Z is the linear
space of normalized cocycles, and E the actual map of unary evaluation. -/
structure Charts (X : U →ₗ[k] W) (E : Z →ₗ[k] W) where
  m : ℕ
  r : ℕ
  source : Vec k m r ≃ₗ[k] U
  target : Vec k m r ≃ₗ[k] W
  image : ∀ y, target y ∈ LinearMap.range E ↔ y.2 = 0
  quotient : ∀ x, (target.symm (X (source x))).2 = x.2

theorem charts_exist [FiniteDimensional k U] [FiniteDimensional k W]
    (X : U →ₗ[k] W) (E : Z →ₗ[k] W)
    (dim : finrank k U = finrank k W)
    (modulo : ∀ y, ∃ x, y - X x ∈ LinearMap.range E) :
    Nonempty (Charts X E) := by
  let P := LinearMap.range E
  let p := P.mkQ
  let q := p.comp X
  have onto : Function.Surjective q := by
    intro z
    obtain ⟨y,rfl⟩ := P.mkQ_surjective z
    obtain ⟨x,hx⟩ := modulo y
    have h : p (y - X x) = 0 := (Submodule.Quotient.mk_eq_zero P).mpr hx
    rw [map_sub, sub_eq_zero] at h
    exact ⟨x,h.symm⟩
  obtain ⟨e,he⟩ := split_surj p P.mkQ_surjective
  obtain ⟨d,hd⟩ := split_surj q onto
  have ranks : finrank k (LinearMap.ker q) = finrank k (LinearMap.ker p) := by
    have hp := e.finrank_eq
    have hq := d.finrank_eq
    rw [finrank_prod] at hp hq
    omega
  let m := finrank k (LinearMap.ker p)
  let r := finrank k (W ⧸ P)
  let b := (finBasis k (W ⧸ P)).equivFun.symm
  let s : Vec k m r ≃ₗ[k] U :=
    ((finBasisOfFinrankEq k (LinearMap.ker q) ranks).equivFun.symm.prodCongr b).trans d
  let t : Vec k m r ≃ₗ[k] W :=
    ((finBasis k (LinearMap.ker p)).equivFun.symm.prodCongr b).trans e
  have ht (x : Vec k m r) : p (t x) = b x.2 := he _
  have hs (x : Vec k m r) : p (X (s x)) = b x.2 := hd _
  refine ⟨⟨m,r,s,t,?_,?_⟩⟩
  · intro y
    change t y ∈ P ↔ _
    have eq : t y ∈ P ↔ p (t y) = 0 := (Submodule.Quotient.mk_eq_zero P).symm
    rw [eq,ht,map_eq_zero_iff b b.injective]
  · intro x
    apply b.injective
    rw [← ht, t.apply_symm_apply, hs]

section Hom
variable {B C R V F : Type u} [Ring B] [Algebra k B]
  [AddCommGroup V] [Module B V] [AddCommGroup F] [Module k F] [Module B F]
  [IsScalarTower k B F] [FiniteDimensional k F]

/-- Finite over the acting ring suffices, even when V is infinite
dimensional over the ground field. -/
theorem finite_Hom_left [Module.Finite B V] : FiniteDimensional k (V →ₗ[B] F) := by
  classical
  obtain ⟨S,hS,span⟩ := Submodule.fg_def.mp (Module.Finite.fg_top (R := B) (M := V))
  letI := hS.fintype
  let L : (V →ₗ[B] F) →ₗ[k] (S → F) := {
    toFun := fun f x => f x.val
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  apply FiniteDimensional.of_injective L
  intro f g h
  apply LinearMap.ext
  intro v
  have hv : v ∈ Submodule.span B S := by rw [span]; exact Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem v hmem => exact congrFun h ⟨v,hmem⟩
  | zero => rw [map_zero,map_zero]
  | add a b _ _ ha hb => rw [map_add,map_add,ha,hb]
  | smul b a _ ha => rw [map_smul,map_smul,ha]

end Hom

#print axioms charts_exist
#print axioms finite_Hom_left
end HigherReconstruction.HHPrimitive

