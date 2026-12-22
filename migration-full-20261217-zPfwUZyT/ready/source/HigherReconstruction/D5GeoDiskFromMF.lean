import HigherReconstruction.D5GeoDiskFromCB
import HigherReconstruction.D5GeoMFOddShift

/-!
The data supplied for the two fibres are now independent presentations
of morphism classes. In particular the surface datum no longer includes
an algebra map from the threefold or the long exact sequence.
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
variable [CharZero K] {c d : K} {A A' L L' : AlgebraDG K}


open HHPrimitive Simples Transfer

structure RawSurface {c : K} {W : Type u} [Ring W] [Algebra K W] (X : Fold K (Quot c) W) where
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
  source : Fibre.MF.Models F X
  time : source.even.q (F.time cut)=parameter c
  P : Type u
  [ring : Ring P]
  [alg : Algebra K P]
  D : Diagram (0 : Weyl.Vec K) P
  presentation : Presented D
  hilbert : MOV.Hilbert D
  U : Type u
  [uring : Ring U]
  [ualg : Algebra K U]
  Y : Fold K P U
  target : Fibre.MF.Models (cut.reduce F) Y
  shift : (cut.reduce F).Shift K

attribute [local instance] RawSurface.sring RawSurface.tring RawSurface.salg RawSurface.talg
  RawSurface.ring RawSurface.alg RawSurface.uring RawSurface.ualg

def RawSurface.surface {W : Type u} [Ring W] [Algebra K W] {X : Fold K (Quot c) W}
    (Z : RawSurface X) : Surface X where
  P := Z.P
  D := Z.D
  presentation := Z.presentation
  hilbert := Z.hilbert
  U := Z.U
  Y := Z.Y
  ρ := Fibre.MF.Models.special Z.cut Z.source Z.target
  realization := Fibre.MF.Models.realization Z.cut Z.source Z.target Z.time
  h := Z.target.shiftUnit Z.shift
  odd := Z.target.shift_odd Z.shift

theorem graded_of_mf {F : Type u} [Field F] [Algebra (Base K) F]
    (inj : Function.Injective (algebraMap (Base K) F)) (roots : Block.RootCondition F)
    (cb : CB F) (euler : CBK F) (base : Block.RootCondition K)
    (b : Booth A L) (b' : Booth A' L')
    (h : A.Connective) (h' : A'.Connective)
    (p : PeriodFold.Period L) (q : PeriodFold.Period L')
    (m : Mark L (Quot c)) (n : Mark L' (Quot d))
    {C : ResidueDual.Chart K (Red K (Quot c))} {D : ResidueDual.Chart K (Red K (Quot d))}
    (f : ResidueDual.Chart.Duality (build (separated c)) C (p.folded m).actions)
    (g : ResidueDual.Chart.Duality (build (separated d)) D (q.folded n).actions)
    (a : RawSurface (p.folded m)) (a' : RawSurface (q.folded n)) :
    Nonempty (PeriodFold.Pair b b' p q m n (compare c d).iso) := by
  exact graded_of_cb inj roots cb euler base b b' h h' p q m n f g a.surface a'.surface

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
