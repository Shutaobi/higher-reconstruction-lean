import HigherReconstruction.SemilinearExterior
import HigherReconstruction.PairedFiniteReduction

/-!
# Acyclicity for the specified semilinear exterior projection

This checks the literal projection used by the corrected-cycle lift,
rather than substituting an unrelated cone comparison with the same
source and target.
-/
namespace HigherReconstruction.DiagonalSymbolProjection
noncomputable section
open CompletedDiagonalOperators KoszulExteriorCone ExteriorSplit ExteriorCoordinates
open KoszulFiniteExtension PairedFiniteReduction
variable {R T V W : Type*} [CommRing R] [CommRing T]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module T W]
  {f : R →+* T} {g : V →ₛₗ[f] W} {a : Module.Dual R V}

def Exact (a : Module.Dual R V) (g : V →ₛₗ[f] W) : Prop :=
  ∀ x : Ext R V, contract a x = 0 → SemilinearExterior.map f g x = 0 →
    ∃ y, contract a y = x ∧ SemilinearExterior.map f g y = 0

section
variable {V' W' : Type*} [AddCommGroup V'] [Module R V'] [AddCommGroup W'] [Module T W']
    (e : V ≃ₗ[R] V') (t : W ≃ₗ[T] W') (g' : V' →ₛₗ[f] W')

theorem square (h : ∀ v, g' (e v) = t (g v)) (x : Ext R V) :
    SemilinearExterior.map f g' (exteriorCongr e x) =
    exteriorCongr t (SemilinearExterior.map f g x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [AlgEquiv.commutes,SemilinearExterior.map_coefficient,SemilinearExterior.map_coefficient,
      AlgEquiv.commutes]
  | add x y hx hy => simp only [map_add,hx,hy]
  | ι_mul x v hx =>
    change SemilinearExterior.map f g' (exteriorCongr e (ExteriorAlgebra.ι R v * x)) =
      exteriorCongr t (SemilinearExterior.map f g (ExteriorAlgebra.ι R v * x))
    simp only [map_mul,exteriorCongr_creation,SemilinearExterior.map_ι,h,hx]

theorem Exact.transport (h : ∀ v, g' (e v) = t (g v)) (ha : Exact a g) :
    Exact (a.comp e.symm.toLinearMap) g' := by
  intro x hx hk
  obtain ⟨z,rfl⟩ := (exteriorCongr e).surjective x
  rw [exteriorCongr_contract,← (exteriorCongr e).map_zero] at hx
  rw [square e t g' h,← (exteriorCongr t).map_zero] at hk
  obtain ⟨w,hw,hw'⟩ := ha z ((exteriorCongr e).injective hx) ((exteriorCongr t).injective hk)
  exact ⟨exteriorCongr e w,by rw [exteriorCongr_contract,hw],by rw [square e t g' h,hw',map_zero]⟩
end

def append (g : V →ₛₗ[f] W) : (V × R) →ₛₗ[f] (W × T) where
  toFun p := (g p.1,f p.2)
  map_add' _ _ := Prod.ext (map_add g _ _) (map_add f _ _)
  map_smul' _ _ := Prod.ext (map_smulₛₗ g _ _) (map_mul f _ _)

theorem old (g : V →ₛₗ[f] W) (x : Ext R V) :
    SemilinearExterior.map f (append g) (embed x) = embed (SemilinearExterior.map f g x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [AlgHom.commutes,SemilinearExterior.map_coefficient,SemilinearExterior.map_coefficient,
      AlgHom.commutes]
  | add x y hx hy => simp only [map_add,hx,hy]
  | ι_mul x v hx =>
    change SemilinearExterior.map f (append g) (embed (ExteriorAlgebra.ι R v * x)) =
      embed (SemilinearExterior.map f g (ExteriorAlgebra.ι R v * x))
    simp only [map_mul,embed_creation,SemilinearExterior.map_ι,hx]
    have he : append g (v,0) = (g v,0) := Prod.ext rfl (map_zero f)
    rw [he]

theorem blocks (g : V →ₛₗ[f] W) (x y : Ext R V) :
    SemilinearExterior.map f (append g) (assemble (x,y)) =
      assemble (SemilinearExterior.map f g x,SemilinearExterior.map f g y) := by
  have h : append g axis = axis := Prod.ext (map_zero g) (map_one f)
  rw [assemble_apply,assemble_apply,map_add,map_mul,old,old,eps,SemilinearExterior.map_ι,h]
  rfl

theorem Exact.step (r : R) (ha : Exact a g) : Exact (splitWeight a r) (append g) := by
  intro x hx hk
  obtain ⟨v,w,rfl⟩ := as_blocks x
  rw [split_d] at hx
  rw [blocks] at hk
  obtain ⟨hv,hw⟩ := assemble_eq_zero hx
  obtain ⟨kv,kw⟩ := assemble_eq_zero hk
  obtain ⟨l,hl,kl⟩ := ha w (neg_eq_zero.mp hw) kw
  obtain ⟨m,hm,km⟩ := ha (v+r • l) (by rw [map_add,map_smul,hl,hv])
    (by rw [map_add,kv,SemilinearExterior.map_scalar,kl,smul_zero,zero_add])
  exact ⟨assemble (m,-l),by rw [split_d,hm,map_neg,hl,smul_neg,neg_neg,← sub_eq_add_neg,
    add_sub_cancel_right],by rw [blocks,map_neg,km,kl,neg_zero,← Prod.zero_eq_mk,map_zero]⟩

#print axioms Exact.transport
#print axioms Exact.step
end
end HigherReconstruction.DiagonalSymbolProjection
