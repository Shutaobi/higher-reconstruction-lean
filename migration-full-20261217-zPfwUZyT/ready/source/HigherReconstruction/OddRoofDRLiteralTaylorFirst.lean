import HigherReconstruction.HHBCSelectedTaylorFirst

/-! Recover the full signed one-tensor from the degreewise first map. The
zero source differential is essential: a general quasi-isomorphism need
not be injective on cochains. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TaylorFirstRead
open TargetAction DiscChart Grid.Sym
open HigherReconstruction.DiagonalTower (Chain Quasi)
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open scoped TensorProduct DirectSum Classical
set_option Elab.async false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 135000

variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
  {P : Palette k I} {W : ℕ}
local notation "A" => Mixed.Grade k I W 1
local notation "J" => SourcePair.SourceFixed k I W

theorem quasi_first_injective [CharZero k]
    (f : Chain (source k I W 1) (target P .even (W:ℤ) 1)) (hf : Quasi f) :
    ∀ p, Function.Injective (f.app p) := by
  have detect (n : ℤ) (z : (source k I W 1).X (n+1)) (e : f.app (n+1) z = 0) : z = 0 := by
    obtain ⟨_,ha⟩ := hf.detect n z rfl ⟨0,by rw [map_zero,e]⟩
    exact ha.symm
  intro p
  suffices Function.Injective (f.app (p-1+1)) by
    exact Eq.mp (congrArg (fun q : ℤ => Function.Injective (f.app q)) (sub_add_cancel p 1)) this
  intro x y e
  exact sub_eq_zero.mp (detect (p-1) (x-y) (by rw [map_sub,e,sub_self]))

def sourceSingle : Mixed.Graded k I W 1 →ₗ[k] J 1 :=
  (SourcePair.sourceOrbit (k:=k) (I:=I) (W:=W) 1).comp
    (SourcePair.single (k:=k) (I:=I) (W:=W) 1).symm.toLinearMap

omit [Fintype I] in
theorem sourceSingle_input (p : ℤ) (x : A p) :
    sourceSingle (DirectSum.lof k ℤ A p x) = input p x := by
  unfold sourceSingle input
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe]
  apply congrArg (SourcePair.sourceOrbit (k:=k) (I:=I) (W:=W) 1)
  apply (SourcePair.single (k:=k) (I:=I) (W:=W) 1).injective
  rw [LinearEquiv.apply_symm_apply,SourcePair.single,Mixed.pureInput]
  exact (PiTensorProduct.subsingletonEquiv_apply_tprod (0 : Fin 1)
    (fun _ => Mixed.includeGrade 1 p x)).symm

omit [Fintype I] in
theorem sourceSingle_surjective :
    Function.Surjective (sourceSingle (k:=k) (I:=I) (W:=W)) := by
  intro z
  refine ⟨SourcePair.single 1 z.val, ?_⟩
  rw [sourceSingle, LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  apply Subtype.ext
  change Action.orbit (TargetAction.signed (k:=k) A 1) z.val = z.val
  rw [Action.orbit_scale _ z.property,Fintype.card_perm,Fintype.card_fin,Nat.factorial_one,
    Nat.cast_one,one_smul]

#print axioms quasi_first_injective
#print axioms sourceSingle_input
#print axioms sourceSingle_surjective
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TaylorFirstRead
