import D5ActualPublishedCentralReducedMarkedColumn
import HigherReconstruction.D5GeoCompletedChartRankFrame
import HigherReconstruction.GHNonfree
import HigherReconstruction.GLTriple

/-! The closed frame test on the actual chosen completed End and its
literal time reduction, without replacing either algebra by a tensor
model. The central basic-frame assertion is kept as a hypothesis
about exactly the reduced original marks. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open HROriginalPublishedIndependentCompleted HROriginalPublishedCentralCut
open Moment.Transfer.GeometryMap.Reduction
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
variable {T : (publishedIndependentCompleted K c i hi).Modules}
variable {T' : (publishedCompletedCentralSurface K c i hi).Modules}

local notation "R₀" => Local.BaseRing c
local notation "α₀" => nativeD5PublishedCompletedGammaForTimeCut K c i hi
local notation "β₀" => nativeD5PublishedCentralGamma K c i hi

abbrev NativeD5PublishedActualCompletedEndFinite
    (T : (publishedIndependentCompleted K c i hi).Modules) : Prop :=
  letI : Algebra R₀ (End T) := nativeActualGlobalEndBaseAlgebra α₀ T
  Module.Finite R₀ (End T)

abbrev NativeD5PublishedActualCentralBasicFrame
    (cut : NativeD5PublishedActualCentralMarkedTimeCut K c i hi T T')
    (v : Option (Fin 5) → End T) : Prop :=
  letI : Algebra R₀ (End T) := nativeActualGlobalEndBaseAlgebra α₀ T
  letI : Algebra (centralRing K) (End T') := nativeActualGlobalEndBaseAlgebra β₀ T'
  Summands.Basic (fun a => cut.red (v a))

theorem nativeD5PublishedCompleted_mckay_of_sameCentralBasic
    (cut : NativeD5PublishedActualCentralMarkedTimeCut K c i hi T T')
    (finite : NativeD5PublishedActualCompletedEndFinite K c i hi T)
    (v : Option (Fin 5) → End T) (idem : ∀ a, v a * v a = v a)
    (basic : NativeD5PublishedActualCentralBasicFrame K c i hi cut v) :
    Restriction.McKay v := by
  letI : IsLocalRing R₀ := local_ring c
  letI : Algebra R₀ (End T) := nativeActualGlobalEndBaseAlgebra α₀ T
  letI : Algebra (centralRing K) (End T') := nativeActualGlobalEndBaseAlgebra β₀ T'
  letI : Module.Finite R₀ (End T) := finite
  let r : End T →+* End T' := cut.red
  have ht : (timeMap c).t ∈ IsLocalRing.maximalIdeal R₀ := by
    change Local.time c ∈ IsLocalRing.maximalIdeal R₀
    exact Local.in_maximal c _ List.mem_cons_self
  have hk : ∀ x : End T, r x = 0 ↔ ∃ y : End T, (timeMap c).t • y = x := cut.kernel
  have hb : Summands.Basic (r ∘ v) := basic
  exact ⟨idem, Affine.ChartLift.finite_frame (R := R₀) (A := End T) (D := End T')
    ht r hk v (r ∘ v) hb rfl⟩

#print axioms nativeD5PublishedCompleted_mckay_of_sameCentralBasic
end HigherReconstruction.D5ActualAffine
end
