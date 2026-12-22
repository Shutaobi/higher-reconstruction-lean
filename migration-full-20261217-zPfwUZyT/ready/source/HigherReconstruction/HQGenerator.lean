import HigherReconstruction.HQPin

/-!
# Lift over the unrolled model with its prescribed labelled surface action
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
open GenericDoubleRoot Singular
open Ordered Odd ResidueDual ResidueDual.Series Transfer
attribute [local instance] Ordered.scalars tower
open HigherReconstruction.HHPrimitive.COS HigherReconstruction.Periodic PeriodFold
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule
attribute [local instance] disk_finite fibre Surface.ring Surface.alg Surface.uring Surface.ualg
open HHPrimitive Simples Fibre.MF
attribute [local instance] Exhibit.sring Exhibit.tring Exhibit.salg Exhibit.talg
  Exhibit.ring Exhibit.alg
universe u
variable {K : Type u} [Field K] {c d : K} {A A' L L' : AlgebraDG K}
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500



namespace Exhibit
variable {U : Exhibit c L}

theorem Pinned.generator (u : U.Pinned) (s : Splitting c) (a : Odd.Dual U.source) :
    ∃ w, U.Chosen w := by
  obtain ⟨rank,_,_,row,_⟩ := generic_comparison s U.raw.surface
  have comm : U.target.i (U.D.E 1) * U.v.val = U.v.val * U.target.i (U.D.E 1) :=
    (u.move 1).symm
  exact fixed_generator U.presentation U.hilbert U.sequence u.onto (u.marks 1)
    row rank.le U.v (U.special.models.labelOdd U.shift) comm a

theorem Pinned.chosen [CharZero K] {F : Type u} [Field F] [Algebra (Base K) F]
    (u : U.Pinned) (inj : Function.Injective (algebraMap (Base K) F))
    (roots : Block.RootCondition F) (cb : CB F) (euler : CBK F)
    (a : Odd.Dual U.source) :
    (∃ w, U.Chosen w) ∧ Odd.Row K (second c) ∧ GenericallyScalar K (second c) := by
  obtain ⟨s⟩ := splitting_from_cb c inj roots cb euler
  obtain ⟨_,_,_,row,simple⟩ := generic_comparison s U.raw.surface
  exact ⟨u.generator s a,row,simple⟩

#print axioms Pinned.generator
#print axioms Pinned.chosen
end Exhibit

end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk

