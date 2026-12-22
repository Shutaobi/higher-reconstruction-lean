import HigherReconstruction.D5GeoKoszulGraded
import HigherReconstruction.HQSurface

/-!
The data before choosing either fibre frame. The same choice yields
the marked stable algebra, the actual specialization, the reflected
shift, and the comparison for every given path. No hypothesis on an
odd lift, an orbit, or its conjugation is included.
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

open Fibre.McKay

structure MarkedData (c : K) where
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
  mckay : McKayClass K A
  P : Type u
  [ring : Ring P]
  [alg : Algebra K P]
  D : Diagram (0 : Weyl.Vec K) P
  p : Presented D
  m : MOV.Hilbert D

attribute [local instance] MarkedData.addM MarkedData.baseM MarkedData.vecM MarkedData.scalars MarkedData.ambient
  MarkedData.compatible MarkedData.addA MarkedData.modA MarkedData.ring MarkedData.alg


namespace MarkedData
variable (T : MarkedData c) (base : Block.RootCondition K)

def chosen : MarkedComparison T.s T.A T.D :=
  Classical.choose (T.data.pinned T.mckay T.p T.m base)

abbrev Path (L : AlgebraDG K) := Zigzag (Roll.L K (T.chosen base).U.mf) L

variable (path : T.Path base L)

def showModel : Exhibit c L :=
  let b := T.chosen base
  b.U.exhibit b.φ b.match_disk path T.p T.m b.θ b.j

theorem pinned : (T.showModel base path).Pinned :=
  Classical.choose_spec (T.data.pinned T.mckay T.p T.m base) path

theorem regularity : Result c T.M := (after_deletion T.data.forget).1

theorem no_socle : (T.chosen base).U.frame.FourThree :=
  (T.chosen base).U.fourThree T.regularity

end MarkedData

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
