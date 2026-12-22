import HigherReconstruction.D5GeoDiskFromMF
import HigherReconstruction.D5GeoSuperIso
import HigherReconstruction.D5GeoBoothMark

/-!
One-fibre comparison data: a marked integer-unrolled MF model, its
specific comparison zigzag with the enhanced endomorphism algebra, and
the ordinary data for its surface cut. There is no folded algebra,
odd action, product, reduction map or degree-two period among the
fields. The Booth arrow with its own domain is supplied separately.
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

structure Exhibit (c : K) (L : AlgebraDG K) where
  S : Type u
  T : Type u
  [sring : CommRing S]
  [tring : CommRing T]
  [salg : Algebra K S]
  [talg : Algebra K T]
  cut : Fibre.Disk K S T
  f : S
  m : ℕ
  n : ℕ
  F : Fibre.MF S f m n
  mark : F.Even K (Quot c)
  time : mark.classes.q (F.time cut)=parameter c
  path : Zigzag (Roll.L K F) L
  P : Type u
  [ring : Ring P]
  [alg : Algebra K P]
  D : Diagram (0 : Weyl.Vec K) P
  presentation : Presented D
  hilbert : MOV.Hilbert D
  special : (cut.reduce F).Even K P
  shift : (cut.reduce F).Shift K

attribute [local instance] Exhibit.sring Exhibit.tring Exhibit.salg Exhibit.talg
  Exhibit.ring Exhibit.alg

namespace Exhibit
variable (U : Exhibit c L)

def along := Graded.path U.path
def period : PeriodFold.Period L := U.along.period (Roll.period K U.F)
def label : Mark L (Quot c) := U.along.mark (Roll.mark U.mark)

theorem mark_eq (x : U.F.ZE K) :
    U.label.label (U.path.equiv 0 ((Roll.classesE K U.F (i:=0) rfl).q x)) = U.mark.classes.q x :=
  Roll.marked U.mark U.along x

theorem period_eq :
    cls L 2 U.period.x =
      U.path.equiv 2 ((Roll.classesE K U.F (i:=2) rfl).q (U.F.unity K)) :=
  U.along.period_x (Roll.period K U.F)

theorem inverse_eq :
    cls L (-2) U.period.y =
      U.path.equiv (-2) ((Roll.classesE K U.F (i:=-2) rfl).q (U.F.unity K)) :=
  U.along.period_y (Roll.period K U.F)

def raw : RawSurface (U.period.folded U.label) where
  S := U.S
  T := U.T
  cut := U.cut
  f := U.f
  m := U.m
  n := U.n
  F := U.F
  source := Roll.models U.mark U.along
  time := U.time
  P := U.P
  D := U.D
  presentation := U.presentation
  hilbert := U.hilbert
  U := (U.cut.reduce U.F).Coh K
  Y := U.special.fold
  target := U.special.models
  shift := U.shift

end Exhibit

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
