import HigherReconstruction.D5GeoKernelFold
import HigherReconstruction.PeifferStableDuality
import HigherReconstruction.PeifferARMap
/-! No second call to duality. Only the coefficient source changes,
by one explicit bimodule equivalence. All local-duality, stable-Hom,
Ext² and Čech terms are literally the initial ones. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace BarRead
open HHPrimitive HHPrimitive.COS HHBarMap HHBarMap.DGSide Periodic PeriodFold
open PeifferBar PeifferBar.Adjoined PeifferLinear PeifferBridge TwoTerm
universe u
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 125000
set_option maxRecDepth 7600

attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule
variable {R : Type u} [Ring R] [Algebra k R]
    {L : AlgebraDG k} (b : Booth (full W) L)
    (p : Period L) (m : Mark L R) (e : W.words.fragment.H0 ≃ₐ[k] R)
    (u : ∀ x, e (fullH0 W x) = m.label (b.xi.onH 0 x))
    (s : (balanced W).Choice)

open ResidueDual
variable {S : Type u} [Ring S] [Algebra k S] [Algebra (O k) S]
    [IsScalarTower k (O k) S]
    {F : Parameter k R S} {C : ResidueDual.Chart k S}
    (d : ResidueDual.Chart.Duality F C (p.folded m).actions)

def preimage (u : ∀ x, e (fullH0 W x) = m.label (b.xi.onH 0 x)) :
    ResidueDual.Chart.Duality F C (ResidueDual.pull e.symm (Kernel.actions s)) where
  V := d.V
  stable := d.stable
  booth := (folded W b p m).trans d.booth
  booth_left a x := by
    rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,ResidueDual.pull_left,
      folded_left W b p m e u s,e.apply_symm_apply,d.booth_left]
  booth_right x a := by
    rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,ResidueDual.pull_right,
      folded_right W b p m e u s,e.apply_symm_apply,d.booth_right]
  iw43 := d.iw43
  D := d.D
  ext := d.ext
  iw := d.iw
  iw_onto := d.iw_onto
  iw_ker := d.iw_ker
  iw_left := d.iw_left
  iw_right := d.iw_right
  E := d.E
  seed := d.seed
  ld := d.ld
  ld_left := d.ld_left
  ld_right := d.ld_right

def duality (u : ∀ x, e (fullH0 W x) = m.label (b.xi.onH 0 x)) :
    ResidueDual.Chart.Duality (F.relabel e.symm) C (Kernel.actions s) :=
  (preimage W b p m e s d u).relabel e.symm

theorem pairing (x : LinearMap.ker (balanced W).bd) :
    (duality W b p m e s d u).pairing x = d.pairing (folded W b p m x) := rfl

theorem omega (x : LinearMap.ker (balanced W).bd) :
    (duality W b p m e s d u).omega x = d.omega (folded W b p m x) := rfl

end BarRead
end HigherReconstruction.D5Contact.Formal.Geometry
