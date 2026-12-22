import HigherReconstruction.OddRoofFlowSeries
import HigherReconstruction.DiagonalNormalKeyAtom
/-! Finite homogeneous Laurent tables. Each output word sees only
finitely many positive input coordinates, including mixed Euler
products. There is no bound on the full alphabet of Laurent powers. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof

namespace PolyComparison.Flow
open Finset
open DiscChart
variable {P : Palette k I} {o : Weight.Labels I} {W : ℕ}

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open Weight (Key wt)
namespace Grid
open scoped Classical
variable {p q r s : ℤ} {x : LP k I} {u v : Word k I}
variable {js ks : List (Key I)} {j : Key I}


def deg (j : Key I) : ℤ := Weight.deg j.s j.r
def depth (W : ℕ) (js : List (Key I)) : ℤ := (js.map (Weight.wt W)).sum
def index (js : List (Key I)) : ℤ := (js.map (fun j => deg j-1)).sum + 1
def Good (W : ℕ) (js : List (Key I)) : Prop := ∀ j ∈ js, 1 ≤ Weight.wt W j

def atom (k : Type) [Field k] (j : Key I) : Letter k I := (deg j,Cut.keyAtom j (1:k))
def letters (k : Type) [Field k] (js : List (Key I)) : Word k I := js.map (atom k)

omit [Fintype I] [DecidableEq I] in
theorem out_letters (k : Type) [Field k] (js : List (Key I)) :
    out (letters k js) = index js := by
  simp [out,letters,index,Function.comp_def,shift,atom]

omit [Fintype I] in
theorem good_append : Good W (js++ks) ↔ Good W js ∧ Good W ks := by
  simp [Good,or_imp,forall_and]

omit [Fintype I] in
theorem Good.nonneg (g : Good W js) : 0 ≤ depth W js := by
  induction js with
  | nil => exact le_rfl
  | cons j js ih =>
    have hj := g j List.mem_cons_self
    have hm := ih (fun i hi => g i (List.mem_cons_of_mem _ hi))
    change 0 ≤ Weight.wt W j + depth W js
    omega

omit [Fintype I] in
theorem Good.le (g : Good W js) (h : j ∈ js) : Weight.wt W j ≤ depth W js := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem h
  obtain ⟨ha,hb⟩ := good_append.mp g
  have h₀ := ha.nonneg
  have h₁ := (show Good W b from fun i hi => hb i (List.mem_cons_of_mem _ hi)).nonneg
  change Weight.wt W j ≤ (List.map (Weight.wt W) (a++j::b)).sum
  rw [List.map_append,List.sum_append,List.map_cons,List.sum_cons]
  unfold depth at *
  omega

omit [Fintype I] in
theorem bounded (k : Type) [Field k] (g : Good W js) :
    Bound W (depth W js) (letters k js) := by
  induction js with
  | nil => exact .empty
  | cons j js ih =>
    have h := Cut.keyAtom_mem W j (1:k) (p:=deg j) rfl le_rfl
    exact (Bound.one h (g _ List.mem_cons_self)).concat
      (ih (fun i hi => g i (List.mem_cons_of_mem _ hi)))

theorem finite_band (hW : 1 < W) (p : ℤ) (m : ℕ) :
    Set.Finite {j : Key I | deg j=p ∧ 1 ≤ Weight.wt W j ∧ Weight.wt W j ≤ (m:ℤ)} := by
  let L := range (m+1)
  have hs (c : ℕ) : Set.Finite {j : Key I | Weight.Fits p (fun i => Weight.wt W i=(c:ℤ)) j} :=
    Set.finite_coe_iff.mp (Weight.finite_keys hW)
  apply (L.finite_toSet.biUnion (fun c _ => hs c)).subset
  intro j h
  change deg j=p ∧ 1 ≤ Weight.wt W j ∧ Weight.wt W j ≤ (m:ℤ) at h
  refine Set.mem_iUnion₂.mpr ⟨(Weight.wt W j).toNat,mem_range.mpr (by omega),h.1,?_⟩
  change Weight.wt W j = ((Weight.wt W j).toNat:ℤ)
  omega

def keys (I : Type) [Fintype I] [DecidableEq I] (hW : 1 < W) (p : ℤ) (m : ℕ) :
    Finset (Key I) := (finite_band (I:=I) hW p m).toFinset

theorem mem_keys {hW : 1 < W} {m : ℕ} :
    j ∈ keys I hW p m ↔ deg j=p ∧ 1 ≤ Weight.wt W j ∧ Weight.wt W j ≤ (m:ℤ) :=
  Set.Finite.mem_toFinset _

#print axioms out_letters
#print axioms good_append
#print axioms Good.le
#print axioms bounded
#print axioms finite_band
#print axioms mem_keys
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
