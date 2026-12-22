import HigherReconstruction.D5GeoConnected
import HigherReconstruction.D5GeoTelescoping

/-! # Combining the two orientations of each of the four edges -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

open Edge

theorem all_edges {W : Type*} [AddCommGroup W] (f : Edge → W) :
    ∑ j, f j = (f u₁ + f v₁) + (f u₂ + f v₂) +
      (f Edge.plus + f qplus) + (f Edge.minus + f qminus) := by
  rw [show (Finset.univ : Finset Edge) =
    {u₁,u₂,Edge.plus,Edge.minus,v₁,v₂,qplus,qminus} from rfl]
  simp
  abel

variable {S : Type*} [Ring S]

def flux (U p : Edge → S) : S := ∑ j, bracket (U j) (p j)

theorem flux_add (U p q : Edge → S) : flux U (p+q) = flux U p + flux U q := by
  simp only [flux,Pi.add_apply,bracket,mul_add,add_mul,add_sub_add_comm,Finset.sum_add_distrib]

theorem flux_sub (U p q : Edge → S) : flux U (p-q) = flux U p - flux U q := by
  simp only [flux,Pi.sub_apply,bracket,mul_sub,sub_mul,Finset.sum_sub_distrib]
  abel

theorem flux_single (U : Edge → S) (j : Edge) (y : S) :
    flux U (fun i => if i=j then y else 0) = bracket (U j) y := by
  rw [flux,Finset.sum_eq_single j,if_pos rfl]
  · intro i _ ne; simp [ne,bracket]
  · simp

def oriented (g : Edge → S) : S :=
  g u₁ + g u₂ + g Edge.plus + g Edge.minus

def moment (U : Edge → S) : S := oriented (fun j => bracket (U j) (U (rev j)))

namespace Disk
open GenericDoubleRoot Singular
variable {K : Type*} [Field K] (a : Weyl.Vec (Base K))

def net (s : Edge → K) (j : Edge) : K := s j - s (rev j)

def principal (s : Edge → K) (j : Edge) : A (ideal K) a :=
  PowerSeries.C (s j) • arr (ideal K) a (rev j)

theorem pair (s : Edge → K) (j : Edge) :
    bracket (arr (ideal K) a j) (principal a s j) +
    bracket (arr (ideal K) a (rev j)) (principal a s (rev j)) =
      π (ideal K) a (PowerSeries.C (net s j) • term j) := by
  rw [principal,principal,rev_rev]
  simp only [net,map_sub,map_smul,sub_smul,term,map_mul,arr_apply,bracket,
    mul_smul_comm,smul_mul_assoc,smul_sub]
  abel

theorem principal_weight (s : Edge → K) :
    flux (arr (ideal K) a) (principal a s) = π (ideal K) a (weighted (net s)) := by
  rw [flux,all_edges,weighted,map_add,map_add,map_add,← pair,← pair,← pair,← pair]
  rfl


end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
