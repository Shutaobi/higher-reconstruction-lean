import HigherReconstruction.D5GeoMarkedInput
import HigherReconstruction.HIEndpoint

/-!
The R85 bridge starts with the geometric Čech hypotheses, the ordinary
preprojective presentation and the surface orbit data only. Both
ordinary identifications and the labelled fibre representatives are
constructed simultaneously, before selecting any dg comparisons.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

namespace Disk
open GenericDoubleRoot Singular
universe u
variable {K : Type u} [Field K]

open Ordered Odd ResidueDual ResidueDual.Series
attribute [local instance] Ordered.scalars tower

open HigherReconstruction.HHPrimitive.COS HigherReconstruction.Periodic PeriodFold
set_option synthInstance.maxHeartbeats 50000
set_option maxHeartbeats 980000
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule

attribute [local instance] Transfer.disk_finite fibre Surface.ring Surface.alg Surface.uring Surface.ualg
variable {c d : K} {A A' L L' : AlgebraDG K}



open HHPrimitive Simples Transfer Fibre.MF

open FiniteQuotient Transfer.GeometryMap Transfer.GeometryMap.Reduction
attribute [local instance] Fibre.MF.scalars local_ring noeth
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 800000
set_option maxRecDepth 6500

variable [CharZero K]

structure Family (c : K) where
  M : Type u
  [addM : AddCommGroup M]
  [baseM : Module (Local.BaseRing c) M]
  [vecM : Module K M]
  [scalars : IsScalarTower K (Local.BaseRing c) M]
  [ambient : Module (S K) M]
  [compatible : IsScalarTower (S K) (Local.BaseRing c) M]
  s : Symbols (Stable (Local.BaseRing c) M)
  A : V → Type u
  [addA : ∀ i, AddCommGroup (A i)]
  [modA : ∀ i, Module (centralRing K) (A i)]
  data : SurfaceData s A
  orbit : Orbit K A
  P : Type u
  [ring : Ring P]
  [alg : Algebra K P]
  D : Diagram (0 : Weyl.Vec K) P
  p : Presented D
  m : MOV.Hilbert D

attribute [local instance] Family.addM Family.baseM Family.vecM Family.scalars Family.ambient
  Family.compatible Family.addA Family.modA Family.ring Family.alg

namespace Family
variable (T : Family c)


structure Frames where
  U : Model c T.M
  φ : Stable (Local.BaseRing c) T.M ≃ₐ[K] Quot c
  q : U.actualCut
  θ : Stable (centralRing K) U.surface.Coker ≃ₐ[K] T.P
  e : U.surface.Coker ≃ₗ[centralRing K] (∀ i, T.A i)
  z : V → U.mf.ZE K
  fixed : Matches T.s φ
  wired : Wired T.s U q T.A
  reads : U.Reads φ T.D θ
  first : ∀ i, (U.markedEven φ).classes.q (z i)=Disk.vertex (Weyl.diskArc c) i
  second : ∀ i, (U.reducedEven.transport θ).classes.q
        ((U.mf.cut (Fibre.actual K)).flip.cycles (z i))=T.D.E i
  diagonal : ∀ (i : V) (y : U.surface.Coker) (j : V),
        e (U.zeroFrame.act ((U.mf.cut (Fibre.actual K)).flip.cycles (z i)) y) j =
        if j=i then e y j else 0

theorem frames : Nonempty T.Frames := by
  obtain ⟨U,φ,q,θ,e,z,r,w,h,_,a,b,d⟩ := T.data.both_fibres T.orbit T.p
  exact ⟨⟨U,φ,q,θ,e,z,r,w,h,a,b,d⟩⟩

def chosen : T.Frames := Classical.choice T.frames

theorem permuted : Permuted K T.chosen.U.surface.Coker :=
  T.chosen.wired.permuted T.orbit

end Family

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
