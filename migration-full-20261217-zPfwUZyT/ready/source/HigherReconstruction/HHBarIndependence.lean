import HigherReconstruction.HHBarResolutionLift
import HigherReconstruction.HHBarResolvedHom

/-!
# §4: the actual cohomology comparison is independent of resolution

The maps are induced by precomposing with chain lifts. On cocycles,
a displayed homotopy supplies an explicit boundary with the dg Hom sign.
The pullback thus depends only on the two resolutions of S. It composes,
is the identity for a self-comparison, and has the opposite comparison as
a two-sided inverse. This is the resolution model of Ext between modules
in degree zero.
-/

namespace HigherReconstruction.HHBarMap
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u

variable {k A R Q S T X Y : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  {M : Model k A R} {P : DGSide M Q} {U : RightAct k R S}


namespace Resolution
namespace Lift

variable {D E L : Resolution P U} (f : Lift D E) (W : RightAct k R T)

noncomputable def pull (p : ℤ) : resolvedCochains E W p →ₗ[k] resolvedCochains D W p where
  toFun F := ⟨F.val.comp f.map,by
    constructor
    · intro x q
      rw [LinearMap.comp_apply,f.right,F.property.1,LinearMap.comp_apply]
    · intro i hi x hx
      exact F.property.2 i hi _ (f.grade i x hx)⟩
  map_add' _ _ := Subtype.ext (by apply LinearMap.ext; intro x; rfl)
  map_smul' _ _ := Subtype.ext (by apply LinearMap.ext; intro x; rfl)

theorem pull_apply (p : ℤ) (F : resolvedCochains E W p) (x : D.X) :
    (f.pull W p F).val x = F.val (f.map x) := rfl

theorem pull_comm (p : ℤ) (F : resolvedCochains E W p) :
    f.pull W (p+1) (resolvedD E W p F) = resolvedD D W p (f.pull W p F) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  rw [pull_apply,resolvedD_value,resolvedD_value,pull_apply,f.chain]

noncomputable def pullChain :
    (resolvedSystem E W).Hom (resolvedSystem D W) where
  app p := (f.pull W p).toAddMonoidHom
  comm p F := f.pull_comm W p F

theorem pull_boundary (g : Lift D E) (p : ℤ) (F : resolvedCochains E W (p+1))
    (cycle : resolvedD E W (p+1) F = 0) :
    ∃ b : resolvedCochains D W p, resolvedD D W p b = g.pull W (p+1) F - f.pull W (p+1) F := by
  obtain ⟨H,hH,e⟩ := g.homotopic f
  have h : F.val.comp H ∈ resolvedCochains D W p := by
    constructor
    · intro x q
      rw [LinearMap.comp_apply,hH.1,F.property.1,LinearMap.comp_apply]
    · intro i hi x hx
      exact F.property.2 (i+(-1)) (by omega) _ (hH.2 i x hx)
  have ann (y : E.X) : F.val (E.dg.δ y) = 0 := by
    have z : (resolvedD E W (p+1) F).val y = 0 := by rw [cycle]; rfl
    rw [resolvedD_value] at z
    rw [← sign_smul_involutive (k:=k) (p+1+1) (F.val (E.dg.δ y)),z,smul_zero]
  let b : resolvedCochains D W p := ⟨F.val.comp H,h⟩
  refine ⟨koszulSign k (p+1) • b,?_⟩
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  rw [resolvedD_value]
  change koszulSign k (p+1) • (koszulSign k (p+1) • F.val (H (D.dg.δ x))) =
    F.val (g.map x) - F.val (f.map x)
  rw [sign_smul_involutive,← map_sub,← e,map_add,ann,zero_add]

theorem pull_independent (g : Lift D E) (p : ℤ) (x : (resolvedSystem E W).H p) :
    (f.pullChain W).onH p x = (g.pullChain W).onH p x := by
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    change (f.pullChain W).onH p (z : (resolvedSystem E W).H p) =
      (g.pullChain W).onH p (z : (resolvedSystem E W).H p)
    rw [System.Hom.onH_mk,System.Hom.onH_mk,QuotientAddGroup.eq]
    obtain ⟨b,hb⟩ := f.pull_boundary W g p z.val (AddMonoidHom.mem_ker.mp z.property)
    refine ⟨b,Subtype.ext ?_⟩
    change resolvedD D W p b = -(f.pull W (p+1) z.val) + g.pull W (p+1) z.val
    rw [hb,sub_eq_add_neg]
    exact add_comm _ _

theorem pull_identity (p : ℤ) (x : (resolvedSystem D W).H p) :
    ((identity D).pullChain W).onH p x = x := by
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    change ((identity D).pullChain W).onH p (z : (resolvedSystem D W).H p) =
      (z : (resolvedSystem D W).H p)
    rw [System.Hom.onH_mk]
    rfl

theorem pull_then (g : Lift E L) (p : ℤ) (x : (resolvedSystem L W).H p) :
    (f.pullChain W).onH p ((g.pullChain W).onH p x) =
      ((f.thenMap g).pullChain W).onH p x := by
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    change (f.pullChain W).onH p ((g.pullChain W).onH p (z : (resolvedSystem L W).H p)) =
      ((f.thenMap g).pullChain W).onH p (z : (resolvedSystem L W).H p)
    rw [System.Hom.onH_mk,System.Hom.onH_mk,System.Hom.onH_mk]
    rfl

theorem pull_inverse (g : Lift E D) (p : ℤ) (x : (resolvedSystem D W).H p) :
    (f.pullChain W).onH p ((g.pullChain W).onH p x) = x := by
  rw [pull_then,(f.thenMap g).pull_independent W (identity D),pull_identity]

end Lift

variable (D E : Resolution P U) (W : RightAct k R T)

/-- Canonical comparison on the cohomology of Hom into T. -/
noncomputable def transition (p : ℤ) :
    (resolvedSystem D W).H p ≃+ (resolvedSystem E W).H p where
  toFun := ((compare E D).pullChain W).onH p
  invFun := ((compare D E).pullChain W).onH p
  left_inv := (compare D E).pull_inverse W (compare E D) p
  right_inv := (compare E D).pull_inverse W (compare D E) p
  map_add' := map_add _

theorem transition_apply (p : ℤ) (f : Lift E D) (x : (resolvedSystem D W).H p) :
    transition D E W p x = (f.pullChain W).onH p x :=
  (compare E D).pull_independent W f p x

theorem transition_id (p : ℤ) (x : (resolvedSystem D W).H p) : transition D D W p x = x := by
  rw [transition_apply D D W p (identity D),Lift.pull_identity]

theorem transition_comp (L : Resolution P U) (p : ℤ) (x : (resolvedSystem D W).H p) :
    transition E L W p (transition D E W p x) = transition D L W p x := by
  rw [transition_apply D E W p (compare E D),transition_apply E L W p (compare L E),
    Lift.pull_then]
  exact (transition_apply _ _ _ _ _ _).symm

#print axioms Lift.pull_boundary
#print axioms Lift.pull_independent
#print axioms transition
#print axioms transition_comp

end Resolution
end HigherReconstruction.HHBarMap

