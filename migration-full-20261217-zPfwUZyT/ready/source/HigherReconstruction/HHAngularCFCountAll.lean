import HigherReconstruction.HHAngularCFScan
/-! All occurrences on all source vertices reduced to actual colours.
Slots are read in operator order, not simply sorted by their names. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
universe z
variable {K : Type z} {k I : Type} [Field K] [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b m : ℕ}
namespace Angle
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison.Flow
namespace Motion
variable {P : Palette k I} {J : Type}
open HigherReconstruction.BarCoderivation MvPolynomial
open Weight (Key)

variable {n W : ℕ} {R : Grid.Table P}
open PolyComparison
namespace Stokes
open Finset
namespace Configuration
namespace Cubic
variable {G : Graph b m} {c : Colour b m I} {j : Fin (b+1) → Key I}

open HigherReconstruction.ContactFormal.BarAdjacent
open Star.Occurrence
namespace Flags
variable {V : Type*} [AddCommMonoid V]

variable (D : Ground k m) (P : Palette k I) [LinearOrder K]
   (μ : Volumes K k) (w : List P.S)

def byEdges (e : List (ℕ × I)) : Letters k P.S :=
  ((μ D.b m).weight D.frame * Weight.χ k (pureSign D.frame
    (readGround m (w.map P.g)))) • Graph.encode P (Graph.run P (columns m e) w)

theorem by_flags (js : List (Key I)) :
    piece P μ js w D =
      ∑ v : Slot D.b m → I, number D.source (scan D I v) •
        (if inputs D.source (scan D I v) = js then
          byEdges D P μ w (trace D.source (scan D I v)) else 0) := by
  let F : List (Key I) → List (ℕ × I) → Letters k P.S :=
    fun t es => if t = js then byEdges D P μ w es else 0
  have eq : piece P μ js w D = counted D.source F := by
    rw [← count_all, piece]
    apply sum_congr rfl
    intro a _
    rw [ticketMarks_eq (List.ofFn D.source) D.valid.cubic]
    rfl
  rw [eq,counted,← Equiv.sum_comp (scan D I)]

def wiring (D : Ground k m) (v : Slot D.b m → I) :=
  (reverseSlots D.b m).map (fun e => ((D.target e).val,v e))

theorem by_slots (j : Fin (D.b+1) → Key I) (hj : ∀ i,(j i).s = ∅)
    (hr : ∀ i,(j i).r = 1) (q : serial D.ordering = reverseSlots D.b m) :
    piece P μ (List.ofFn j) w D =
      ∑ v : Slot D.b m → I, if binds D.frame (paintEdges D v) (profile j) then
        multiplicity (profile j) • byEdges D P μ w (wiring D v) else 0 := by
  rw [by_flags]
  apply sum_congr rfl
  intro v _
  have u := bind_iff D v j hj hr
  by_cases e : binds D.frame (paintEdges D v) (profile j)
  · rw [if_pos e,if_pos (u.mpr e),trace_eq,q,number_eq D v j e]
    rfl
  rw [if_neg e,if_neg (mt u.mp e),smul_zero]

theorem neutralized (j : Fin (D.b+1) → Key I) (h : Large j)
    (q : serial D.ordering = reverseSlots D.b m) :
    piece P μ ((List.ofFn j).map CubicSector.neutral) w D =
      ∑ v : Slot D.b m → I, if binds D.frame (paintEdges D v) (profile j) then
        multiplicity (profile j) • byEdges D P μ w (wiring D v) else 0 := by
  rw [List.map_ofFn,by_slots D P μ w (CubicSector.neutral ∘ j) (fun i => (h i).1) (fun _ => rfl) q]
  rfl

#print axioms by_flags
#print axioms by_slots
#print axioms neutralized
end Flags
end Cubic
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
