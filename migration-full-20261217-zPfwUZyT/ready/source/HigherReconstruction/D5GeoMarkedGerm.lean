import HigherReconstruction.D5GeoMarkedInput

/-!
A concrete hypersurface presentation and a choice of dg representatives.
There are no free parity cohomology, shift, period, equivariance or
graded-algebra comparison fields. External data are kept separate.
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

structure Germ (c : K) (L : AlgebraDG K) where
  M : Type u
  [addM : AddCommGroup M]
  [baseM : Module (Local.BaseRing c) M]
  [vecM : Module K M]
  [scalars : IsScalarTower K (Local.BaseRing c) M]
  [ambient : Module (S K) M]
  [compatible : IsScalarTower (S K) (Local.BaseRing c) M]
  U : Model c M
  s : Symbols (Stable (Local.BaseRing c) M)
  φ : Stable (Local.BaseRing c) M ≃ₐ[K] Quot c
  fixed : Matches s φ
  path : Zigzag (Roll.L K U.mf) L
  P : Type u
  [ring : Ring P]
  [alg : Algebra K P]
  D : Diagram (0 : Weyl.Vec K) P
  p : Presented D
  m : MOV.Hilbert D
  θ : Stable (centralRing K) U.surface.Coker ≃ₐ[K] P
  perm : Permuted K U.surface.Coker

attribute [local instance] Germ.addM Germ.baseM Germ.vecM Germ.scalars Germ.ambient
  Germ.compatible Germ.ring Germ.alg

namespace Germ
variable (G : Germ c L)

def surfaceShift : G.U.reduced.Shift K := Classical.choice (G.U.reduced_shift G.perm)
def showModel : Exhibit c L :=
  G.U.exhibit G.φ G.fixed G.path G.p G.m G.θ G.surfaceShift

abbrev Input := G.U.input G.φ

def comparison (I : G.Input) : ResidueDual.Chart.Duality (build (separated c))
    (Model.support G.φ) (G.showModel.period.folded G.showModel.label).actions :=
  G.U.duality G.φ G.fixed G.path G.p G.m G.θ G.surfaceShift I

theorem same_ordinary (z : G.U.mf.ZE K) :
    G.showModel.label.label (G.path.equiv 0 ((Roll.classesE K G.U.mf (i:=0) rfl).q z)) =
      G.φ (Ideal.Quotient.mk (freeIdeal (Local.BaseRing c) G.M) (G.U.frame.act z)) :=
  G.U.exhibit_mark G.φ G.fixed G.path G.p G.m G.θ G.surfaceShift z

end Germ

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
