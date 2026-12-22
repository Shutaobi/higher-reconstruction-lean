import HigherReconstruction.PeifferNodeCert
import HigherReconstruction.PeifferNCCRInput

/-! # The node's own Peiffer kernel directly supplies the residue coefficients
No geometric AR identification or parameter choice on the node is needed.
The entire ordinary algebra maps to the parameter ring. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open HHPrimitive HHBarMap HHBarMap.DGSide COS Periodic
open PeifferLinear PeifferBridge TwoTerm
open ResidueDual IsLocalRing
universe u
attribute [local instance] Series.isLocal Series.isNoetherian
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]
  (c : Node.Computation W.words)
set_option maxHeartbeats 900000

def powerParam : Parameter k W.words.fragment.H0 (O k) where
  q := c.even.toAlgHom
  onto := c.even.surjective
  small := by
    have h : LinearMap.ker c.even.toAlgHom.toLinearMap = ⊥ :=
      LinearMap.ker_eq_bot.mpr c.even.injective
    rw [h]
    infer_instance
  g := c.even.symm.toAlgHom.toRingHom
  scalar x := c.even.apply_symm_apply x
  I := PUnit.{u+1}
  basis := Module.Basis.singleton _ _

omit [Nontrivial W.words.fragment.H0] in
theorem node_left (s : (balanced W).Choice) (a : W.words.fragment.H0)
    (x : LinearMap.ker W.words.bd) :
    c.odd ((Kernel.actions s).left a x) = c.even a * c.odd x := by
  rw [← c.on_kernel s, ← c.on_kernel s x]
  exact (c.bimodule s).coeff.left a x

omit [Nontrivial W.words.fragment.H0] in
theorem node_right (s : (balanced W).Choice) (a : W.words.fragment.H0)
    (x : LinearMap.ker W.words.bd) :
    c.odd ((Kernel.actions s).right x a) = c.odd x * c.even a := by
  rw [← c.on_kernel s, ← c.on_kernel s x]
  exact (c.bimodule s).coeff.right x a

def nodeCoefficients (s : (balanced W).Choice) :
    Coefficients (balanced W) s (powerParam W c).actions where
  e := c.odd.trans (Node.any_read (powerParam W c) c.even).symm
  left a x hx := by
    let f := Node.any_read (powerParam W c) c.even
    apply f.injective
    change f (f.symm (c.odd ((Kernel.actions s).left a ⟨x,hx⟩))) =
      f ((powerParam W c).actions.left a (f.symm (c.odd ⟨x,hx⟩)))
    rw [LinearEquiv.apply_symm_apply, node_left, Node.any_read_left, LinearEquiv.apply_symm_apply]
  right a x hx := by
    let f := Node.any_read (powerParam W c) c.even
    apply f.injective
    change f (f.symm (c.odd ((Kernel.actions s).right ⟨x,hx⟩ a))) =
      f ((powerParam W c).actions.right (f.symm (c.odd ⟨x,hx⟩)) a)
    rw [LinearEquiv.apply_symm_apply, node_right, Node.any_read_right, LinearEquiv.apply_symm_apply]

#print axioms powerParam
#print axioms nodeCoefficients
end HigherReconstruction.PeifferBar.Adjoined

