import HigherReconstruction.DiagonalBRTVBoundedNativeCone31
import HigherReconstruction.DiagonalBRTVSYStalkStalkBounded

/-! The cone of the actual ordinary stalk morphism occupies degrees -1 and 0.
The only differential reads back as the original module map. In particular,
the actual kernel at degree -1 is the module kernel, not a replacement
cohomology datum. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.StalkBounded
open BoundedCoh
universe u
variable {R : Type u} [CommRing R] {M N : Coh R}
variable (f : M.M →ₗ[R] N.M)

def ordinaryStalkCone31 : BoundedCoh R :=
  NativeCone31.cone (ordinary f).val (ordinary f).property

theorem ordinaryStalkCone31_outside (i : ℤ) (hm : i ≠ -1) (h0 : i ≠ 0) :
    Subsingleton ((ordinaryStalkCone31 f).cochain.X i) := by
  letI : Subsingleton ((object N).cochain.X i) := StalkComplex.nonzero_degree_trivial N i h0
  letI : Subsingleton ((object M).cochain.X (i+1)) :=
    StalkComplex.nonzero_degree_trivial M (i+1) (by omega)
  change Subsingleton ((object N).cochain.X i × (object M).cochain.X (i+1))
  infer_instance

def ordinaryStalkCone31_minusOne : (ordinaryStalkCone31 f).cochain.X (-1) ≃ₗ[R] M.M := by
  letI : Subsingleton ((object N).cochain.X (-1)) :=
    StalkComplex.nonzero_degree_trivial N (-1) (by decide)
  change ((object N).cochain.X (-1) × M.M) ≃ₗ[R] M.M
  exact {
    toFun := Prod.snd
    invFun := fun x => (0,x)
    left_inv := fun x => Prod.ext (Subsingleton.elim 0 x.1) rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

def ordinaryStalkCone31_zero : (ordinaryStalkCone31 f).cochain.X 0 ≃ₗ[R] N.M := by
  letI : Subsingleton ((object M).cochain.X 1) :=
    StalkComplex.nonzero_degree_trivial M 1 (by decide)
  change (N.M × (object M).cochain.X 1) ≃ₗ[R] N.M
  exact {
    toFun := Prod.fst
    invFun := fun x => (x,0)
    left_inv := fun x => Prod.ext rfl (Subsingleton.elim 0 x.2)
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem ordinaryStalkCone31_d_minusOne (x : M.M) :
    ordinaryStalkCone31_zero f
      ((ordinaryStalkCone31 f).cochain.d (-1) ((ordinaryStalkCone31_minusOne f).symm x)) = f x := by
  change (show N.M from (object N).cochain.d (-1) 0) + f x = f x
  have h0 : (show N.M from (object N).cochain.d (-1) 0) = 0 := map_zero _
  rw [h0, zero_add]

theorem ordinaryStalkCone31_d_read
    (x : (ordinaryStalkCone31 f).cochain.X (-1)) :
    ordinaryStalkCone31_zero f ((ordinaryStalkCone31 f).cochain.d (-1) x) =
      f (ordinaryStalkCone31_minusOne f x) := by
  simpa only [LinearEquiv.symm_apply_apply] using
    (ordinaryStalkCone31_d_minusOne f (ordinaryStalkCone31_minusOne f x))

def ordinaryStalkCone31_kernel :
    (LinearMap.ker ((ordinaryStalkCone31 f).cochain.d (-1)) : Type u) ≃ₗ[R]
      (LinearMap.ker f : Type u) where
  toFun x := ⟨ordinaryStalkCone31_minusOne f x.val, LinearMap.mem_ker.mpr (by
    rw [← ordinaryStalkCone31_d_read f x.val, LinearMap.mem_ker.mp x.property, map_zero])⟩
  invFun y := ⟨(ordinaryStalkCone31_minusOne f).symm y.val, LinearMap.mem_ker.mpr (by
    apply (ordinaryStalkCone31_zero f).injective
    rw [ordinaryStalkCone31_d_minusOne f y.val, LinearMap.mem_ker.mp y.property, map_zero])⟩
  left_inv x := Subtype.ext ((ordinaryStalkCone31_minusOne f).symm_apply_apply x.val)
  right_inv x := Subtype.ext ((ordinaryStalkCone31_minusOne f).apply_symm_apply x.val)
  map_add' x y := Subtype.ext (map_add (ordinaryStalkCone31_minusOne f) x.val y.val)
  map_smul' a x := Subtype.ext (map_smul (ordinaryStalkCone31_minusOne f) a x.val)

theorem ordinaryStalkCone31_d_surjective_iff :
    Function.Surjective ((ordinaryStalkCone31 f).cochain.d (-1)) ↔ Function.Surjective f := by
  constructor
  · intro h y
    obtain ⟨x,hx⟩ := h ((ordinaryStalkCone31_zero f).symm y)
    refine ⟨ordinaryStalkCone31_minusOne f x, ?_⟩
    rw [← ordinaryStalkCone31_d_read f x, hx, LinearEquiv.apply_symm_apply]
  · intro h y
    obtain ⟨x,hx⟩ := h (ordinaryStalkCone31_zero f y)
    refine ⟨(ordinaryStalkCone31_minusOne f).symm x, (ordinaryStalkCone31_zero f).injective ?_⟩
    exact (ordinaryStalkCone31_d_minusOne f x).trans hx

#print axioms ordinaryStalkCone31_outside
#print axioms ordinaryStalkCone31_minusOne
#print axioms ordinaryStalkCone31_zero
#print axioms ordinaryStalkCone31_d_minusOne
#print axioms ordinaryStalkCone31_d_read
#print axioms ordinaryStalkCone31_kernel
#print axioms ordinaryStalkCone31_d_surjective_iff
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.StalkBounded
end
