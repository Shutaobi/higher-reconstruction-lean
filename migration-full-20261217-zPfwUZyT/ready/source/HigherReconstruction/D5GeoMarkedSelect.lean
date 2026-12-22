import HigherReconstruction.D5GeoMarkedFamily
import HigherReconstruction.D5GeoMarkedGerm

/-!
The same chosen mark before and after cutting the given representative.
All five idempotents, all arrows and the central parameter are retained.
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
attribute [local instance] Family.addM Family.baseM Family.vecM Family.scalars Family.ambient
  Family.compatible Family.addA Family.modA Family.ring Family.alg

namespace Family
variable (T : Family c)


abbrev Path (L : AlgebraDG K) := Zigzag (Roll.L K T.chosen.U.mf) L
variable (path : T.Path L)

def germ : Germ c L where
  M := T.M
  U := T.chosen.U
  s := T.s
  φ := T.chosen.φ
  fixed := T.chosen.fixed
  path := path
  P := T.P
  D := T.D
  p := T.p
  m := T.m
  θ := T.chosen.θ
  perm := T.permuted

theorem labelled (i : V) :
    (T.germ path).showModel.label.label (path.equiv 0
      ((Roll.classesE K T.chosen.U.mf (i:=0) rfl).q (T.chosen.z i))) =
    Disk.vertex (Weyl.diskArc c) i :=
  ((T.germ path).showModel.mark_eq (T.chosen.z i)).trans (T.chosen.first i)

def central : Quot c →ₐ[K] T.P :=
  Even.spec (Fibre.actual K) (T.chosen.U.markedEven T.chosen.φ)
    (T.chosen.U.reducedEven.transport T.chosen.θ)

theorem central_onto : Function.Surjective T.central := T.chosen.reads.1
theorem central_kernel (a : Quot c) : T.central a=0 ↔ ∃ b : Quot c, a=(Disk.t : Base K) • b :=
  T.chosen.reads.2.1 a

theorem central_vertex (i : V) : T.central (Disk.vertex (Weyl.diskArc c) i)=T.D.E i :=
  T.chosen.reads.2.2.1 i

theorem central_arrow (a : Edge) :
    T.central (Disk.standard (Weyl.diskArc c) a)=T.D.X a :=
  T.chosen.reads.2.2.2 a

theorem central_same (i : V) :
    (T.chosen.U.reducedEven.transport T.chosen.θ).classes.q
      ((T.chosen.U.mf.cut (Fibre.actual K)).flip.cycles (T.chosen.z i)) =
    T.central ((T.germ path).showModel.label.label (path.equiv 0
      ((Roll.classesE K T.chosen.U.mf (i:=0) rfl).q (T.chosen.z i)))) := by
  rw [T.labelled,T.central_vertex,T.chosen.second]

end Family

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
