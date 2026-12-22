import D5ActualCBHAffineTraceWeights
import Mathlib.Tactic.FinCases

/-! Homogeneous trace parameter for the original affine D₅ vertex
labels. At s=0 this is literally the signed Cartan moment, not a
second trace-zero presentation. The dually doubled Boddington
parameters are written without assuming that 2 is invertible. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable {R : Type u} [CommRing R]

def originalCBHBoddingtonAllMoment (s : R) (b : Weyl.Vec R) : Option (Fin 5) → R
  | none => s + actualD5AffineMoment b none
  | some j => actualD5AffineMoment b (some j)

theorem originalCBHBoddingtonAllMoment_trace (s : R) (b : Weyl.Vec R) :
    originalCBHBoddingtonAllMoment s b none +
      actualD5FiniteTraceSum (fun j => originalCBHBoddingtonAllMoment s b (some j)) = s := by
  change (s + actualD5AffineMoment b none) +
      actualD5FiniteTraceSum (fun j => actualD5AffineMoment b (some j)) = s
  rw [add_assoc, actualD5AffineMoment_traceExpanded, add_zero]

theorem originalCBHBoddingtonAllMoment_zero (b : Weyl.Vec R) :
    originalCBHBoddingtonAllMoment 0 b = actualD5AffineMoment b := by
  funext j
  cases j with
  | none => exact zero_add _
  | some j => rfl

def originalCBHBoddingtonTwiceMu (l : Option (Fin 5) → R) : Weyl.Vec R :=
  ![l none - l (some 0), l none + l (some 0),
    l none + l (some 0) + 2 * l (some 1),
    l none + l (some 0) + 2 * l (some 1) + 2 * l (some 2),
    l none + l (some 0) + 2 * l (some 1) + 2 * l (some 2) + 2 * l (some 3)]

theorem originalCBHBoddingtonTwiceMu_read (s : R) (b : Weyl.Vec R) (j : Fin 5) :
    originalCBHBoddingtonTwiceMu (originalCBHBoddingtonAllMoment s b) j = s - 2 * b j := by
  fin_cases j
  all_goals simp [originalCBHBoddingtonTwiceMu, originalCBHBoddingtonAllMoment,
    actualD5AffineMoment, Weyl.momentE]
  all_goals ring

theorem originalCBHBoddingtonTwiceGamma_read (s : R) (b : Weyl.Vec R) :
    originalCBHBoddingtonAllMoment s b (some 3) -
      originalCBHBoddingtonAllMoment s b (some 4) = -(2 * b 4) := by
  change (b 3 - b 4) - (b 3 + b 4) = -(2 * b 4)
  ring

#print axioms originalCBHBoddingtonAllMoment_trace
#print axioms originalCBHBoddingtonAllMoment_zero
#print axioms originalCBHBoddingtonTwiceMu_read
#print axioms originalCBHBoddingtonTwiceGamma_read
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
