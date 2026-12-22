import HigherReconstruction.D5GeoKernelCycle
import HigherReconstruction.D5GeoKernelMatrix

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

/-- Pass the actual matrix representative to a coefficient comparison,
before specialising the corner algebra. -/
theorem matrix_word {Y : Type*} (x : Terms W)
    (read : let g := Graded.path z
            let p := g.period (Roll.period k F)
            let m := g.mark (Roll.mark Q)
            (p.folded m).B → Y)
    (χ : F.ZU k → Y)
    (hr : ∀ w, read ((Roll.models Q (Graded.path z)).odd.q w) = χ w) :
    let g := Graded.path z
    let p := g.period (Roll.period k F)
    let m := g.mark (Roll.mark Q)
    ∃ w : F.ZU k, read (folded W b p m (project W x)) = χ w ∧
      z.equiv 1 ((Roll.classesU k F (i:=1) rfl).q w) = raised W b p m (project W x) ∧
      multiply (cls L (-2) p.y) (z.equiv 1 ((Roll.classesU k F (i:=1) rfl).q w)) rfl =
        b.xi.onH (-1) (cls (full W) (-1) (word W x)) := by
  intro g p m
  obtain ⟨w,hw,h,e⟩ := matrix W b Q z (project W x)
  exact ⟨w,(congrArg read hw.symm).trans (hr w),h,
    e.trans (congrArg (b.xi.onH (-1)) (negative_mk W x))⟩

end BarRead
end HigherReconstruction.D5Contact.Formal.Geometry
