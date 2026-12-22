import HigherReconstruction.HHAngularGraphBrace
import HigherReconstruction.OddRoofGridTest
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
abbrev KeyTrack (J I : Type) := Track J (Key I)

open PolyComparison
namespace Stable
theorem chi {p : Var J → ℤ} (u : Stable p) (z : Var J) : Weight.χ k (p z) = Weight.χ k (p 0) :=
  u.sign z

theorem key (x : KeyTrack J I) : Stable (fun z => Grid.deg (readK z x)) := by
  intro z
  change _ % 2 = _ % 2
  dsimp only [Grid.deg,Weight.deg,readK]
  omega

theorem family {B : Type*} (s : Finset B) {f : B → Var J → ℤ} (t : ∀ i ∈ s,Stable (f i)) :
    Stable (fun z => ∑ i ∈ s,f i z) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using fixed (J:=J) 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (t i (Finset.mem_insert_self _ _)).add (ih (fun j hj => t j (Finset.mem_insert_of_mem hj)))

theorem index (l : List (KeyTrack J I)) : Stable (fun z => Grid.index (l.map (readK z))) := by
  unfold Grid.index
  apply Stable.add _ (Stable.fixed 1)
  induction l with
  | nil => exact fixed 0
  | cons x l h =>
    simp only [List.map_cons,List.sum_cons]
    exact ((key x).sub (fixed 1)).add h

theorem shuffle (j : Fin n → KeyTrack J I) (s : Finset (Fin n)) (z : Var J) :
    koszul (fun i => Grid.atom k (readK z (j i))) s =
    koszul (fun i => Grid.atom k (readK 0 (j i))) s := by
  have e : Stable (fun v => ∑ i ∈ s,∑ t ∈ sᶜ,if t < i then
      (Grid.deg (readK v (j i))-1)*(Grid.deg (readK v (j t))-1) else 0) := by
    apply Stable.family
    intro i _
    apply Stable.family
    intro t _
    by_cases l : t < i
    · simp only [if_pos l]
      exact ((key (j i)).sub (fixed 1)).mul ((key (j t)).sub (fixed 1))
    simp only [if_neg l]
    exact fixed 0
  exact e.chi z
end Stable

def chunk (j : Fin n → KeyTrack J I) (s : Finset (Fin n)) : List (KeyTrack J I) :=
  (Probe.order s).map j

theorem chunk_sub (j : Fin n → KeyTrack J I) (s : Finset (Fin n)) (z : Var J) :
    Grid.sublist (fun i => readK z (j i)) s = (chunk j s).map (readK z) := by
  rw [chunk,List.map_map]
  rfl

theorem chunk_tally (j : Fin n → KeyTrack J I) (s : Finset (Fin n)) :
    tally (chunk j s) = ∑ i ∈ s, (j i).2 := by
  have e : (Probe.order s).toFinset = s := by ext i; simp [Probe.order_mem]
  rw [tally,chunk,List.map_map]
  simpa only [e] using (List.sum_toFinset (fun i => (j i).2) (Probe.order_unique s)).symm

theorem chunk_split (j : Fin n → KeyTrack J I) (s : Finset (Fin n)) :
    tally (chunk j s) + tally (chunk j sᶜ) = ∑ i,(j i).2 := by
  rw [chunk_tally,chunk_tally,Finset.sum_add_sum_compl]

namespace Regular
theorem outside (g : Regular P R) (js ks : List (KeyTrack J I)) :
    Operator P (tally js + tally ks) (fun z =>
      Grid.outside R (js.map (readK z)) (ks.map (readK z))) := by
  have e : ∀ z,Weight.χ k (Grid.index (js.map (readK z)) - 1) =
      Weight.χ k (Grid.index (js.map (readK 0)) - 1) := ((Stable.index js).sub (Stable.fixed 1)).chi
  simp only [Grid.outside,e]
  exact ((g js).bracket (g ks) (Stable.index js) (Stable.index ks)).mul _

theorem lhs (g : Regular P R) (j : Fin n → KeyTrack J I) :
    Operator P (∑ i,(j i).2) (fun z => Grid.LHS R (fun i => readK z (j i))) := by
  unfold Grid.LHS
  apply Operator.add
  · have t := (g (List.ofFn j)).differential (Stable.index (List.ofFn j))
    rw [tally_fn] at t
    simp only [List.map_ofFn] at t
    exact t
  apply Operator.mul
  apply Operator.family
  intro s _
  have t := g.outside (chunk j s) (chunk j sᶜ)
  rw [chunk_split] at t
  simp only [Stable.shuffle j s,chunk_sub]
  exact t.mul _

end Regular
#print axioms Stable.shuffle
#print axioms chunk_split
#print axioms Regular.outside
#print axioms Regular.lhs
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
