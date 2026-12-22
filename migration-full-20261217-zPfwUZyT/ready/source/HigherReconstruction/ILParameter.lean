import HigherReconstruction.IJActive

/-!
# The distinguished variable of the reduced stable algebra is precisely a central element from m
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing
universe u
set_option maxRecDepth 6200
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 65000
variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
  [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
  [AddCommGroup M] [Module R M]
local notation "Γ" => Module.End R (R × M)
local notation "V" => R × M
local notation "Vᵛ" => Module.Dual R (R × M)



open ResidueDual Series
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite

section
variable {T B : Type u} [CommRing T] [Ring B] [Algebra k B]
  [Algebra k T] [Algebra T B] [IsScalarTower k T B]
  [IsLocalRing T] [IsNoetherianRing T] [Module.Finite T B]
  [IsAdicComplete (maximalIdeal T) T]
  (res : Function.Surjective (algebraMap k (T ⧸ maximalIdeal T)))
  (dim : DimOne (supportIdeal T B))

theorem chosen_X :
    (chosen res dim).chart.q (algebraMap T B (chooseParameter res dim).t) =
    algebraMap (O k) (chosen res dim).R PowerSeries.X := by
  let t := chooseParameter res dim
  letI := t.closed
  letI := parameterAlgebra k B t.ht
  letI := compatible (k:=k) (A:=B) t.ht
  have e : algebraMap (O k) B PowerSeries.X = algebraMap T B t.t := by
    change algebraMap T B (evaluate (k:=k) t.ht PowerSeries.X) = _
    rw [evaluate_X]
  change (chosen res dim).chart.q (algebraMap T B t.t) = _
  rw [← e]
  rfl

#print axioms chosen_X
end

namespace Order
variable (A : Order k R M) [Module.Finite R M] [Module k M] [IsScalarTower k R M]
  [IsAdicComplete (maximalIdeal R) R]

abbrev pack := Standard.source k A.locus.generator A.res

theorem variable_origin :
    ∃ t ∈ maximalIdeal R, A.pack.chart.q (algebraMap R (Stable R M) t) =
      algebraMap (O k) A.pack.R PowerSeries.X :=
  let d := Standard.stableDim k A.locus.generator
  let t := chooseParameter A.res d
  ⟨t.t,t.ht,chosen_X A.res d⟩

#print axioms pack
#print axioms variable_origin
end Order

end HigherReconstruction.PeifferBar.Adjoined.Modifying

