import HigherReconstruction.D5GeoExhibit

/-! The precise H⁰ compatibility for an independently fixed marking
of the connective quotient. It is tested on cycle representatives. -/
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
attribute [local instance] Exhibit.sring Exhibit.tring Exhibit.salg Exhibit.talg
  Exhibit.ring Exhibit.alg

namespace Exhibit
variable (U : Exhibit c L) (b : Booth A L) (m : Mark A (Quot c))

def Over : Prop := ∀ (x : HHPrimitive.COS.H A 0) (a : U.F.ZE K),
    b.xi.onH 0 x = U.path.equiv 0 ((Roll.classesE K U.F (i:=0) rfl).q a) →
      m.label x = U.mark.classes.q a

theorem over_iff : U.Over b m ↔
    ∀ x, m.label x = U.label.label (b.xi.onH 0 x) := by
  constructor
  · intro o x
    obtain ⟨z,hz⟩ := (U.path.equiv 0).surjective (b.xi.onH 0 x)
    obtain ⟨a,rfl⟩ := (Roll.classesE K U.F (i:=0) rfl).onto z
    rw [o x a hz.symm,← hz,U.mark_eq]
  · intro h x a e
    rw [h,e,U.mark_eq]

theorem over_source : U.Over b (Along.source b U.label) :=
  (U.over_iff b _).mpr (fun _ => rfl)

theorem specified (V : Exhibit d L') (b' : Booth A' L') (m' : Mark A' (Quot d))
    [CharZero K] (o : U.Over b m) (o' : V.Over b' m')
    (p : PeriodFold.Pair b b' U.period V.period U.label V.label (compare c d).iso)
    (x : HHPrimitive.COS.H A 0) :
    m'.label (p.base.g 0 x) = (compare c d).iso (m.label x) := by
  rw [(V.over_iff _ _).mp o',(U.over_iff _ _).mp o,p.base_mark]

end Exhibit

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
