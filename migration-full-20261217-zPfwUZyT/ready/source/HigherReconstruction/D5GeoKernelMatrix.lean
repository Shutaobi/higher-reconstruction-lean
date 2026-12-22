import HigherReconstruction.D5GeoKernelRaised
import HigherReconstruction.D5GeoSuperModels

/-! An actual odd matrix representative. Here U−1 has already been
divided out *only* on the projection, not in the identity in degree
minus one. The latter uses the original second periodicity cycle. -/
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

    {S : Type u} [CommRing S] [Algebra k S] {f : S} {n t : ℕ}
    {F : Fibre.MF S f n t} (Q : F.Even k R)
    (z : Zigzag (Fibre.MF.Roll.L k F) L)
open Fibre.MF

theorem matrix (x : LinearMap.ker (balanced W).bd) :
    let g := Graded.path z
    let p := g.period (Roll.period k F)
    let m := g.mark (Roll.mark Q)
    ∃ w : F.ZU k, (Roll.models Q g).odd.q w = folded W b p m x ∧
      z.equiv 1 ((Roll.classesU k F (i:=1) rfl).q w) = raised W b p m x ∧
      multiply (cls L (-2) p.y) (z.equiv 1 ((Roll.classesU k F (i:=1) rfl).q w)) rfl =
        b.xi.onH (-1) (negative W x) := by
  intro g p m
  obtain ⟨w,hw⟩ := (Roll.models Q g).odd.onto (folded W b p m x)
  have h : z.equiv 1 ((Roll.classesU k F (i:=1) rfl).q w) = raised W b p m x := by
    apply p.π_injective
    exact congrArg Subtype.val (hw.trans (raised_project W b p m x).symm)
  exact ⟨w,hw,h,by rw [h,raised_left]⟩

end BarRead
end HigherReconstruction.D5Contact.Formal.Geometry
