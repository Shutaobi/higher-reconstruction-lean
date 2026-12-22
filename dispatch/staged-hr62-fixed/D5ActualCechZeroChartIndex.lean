import D5ActualCechZeroSlotReadback

/-! Reindex the actual zero slots by their original singleton charts.
No permutation of the finite ordered atlas or replacement of an open. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X : Scheme.{u}} {m : ℕ}

def nativeActualCechZeroChartIndex (s : Intersection m 0) : Fin m :=
  (Finset.card_eq_one.mp s.property).choose

theorem nativeActualCechZeroOpen_eq_originalChart (U : Fin m → X.Opens) (s : Intersection m 0) :
    nativeActualCechZeroOpen U s = U (nativeActualCechZeroChartIndex s) := by
  have hs : s = nativeActualCechZeroSlot (nativeActualCechZeroChartIndex s) :=
    Subtype.ext (Finset.card_eq_one.mp s.property).choose_spec
  exact (congrArg (nativeActualCechZeroOpen U) hs).trans (nativeActualCechZeroOpen_mk U _)

#print axioms nativeActualCechZeroChartIndex
#print axioms nativeActualCechZeroOpen_eq_originalChart
end HigherReconstruction.D5ActualAffine
end
