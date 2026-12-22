import HigherReconstruction.OddRoofGridBand
import HigherReconstruction.HHAngularGraphPure
/-! On scalar inputs the only accessible labels are the pure ones. A
finite enlargement includes every label of every term at the given
arity; it does not require a truncation or finiteness hypothesis on f. -/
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

open Edge
open Edge.Geometry (sourceKey)
open Graph.Angular (Mon Term specialize)
variable {K : Type*} [Field K] [CharZero k] {G : Geometry K k}
variable {R : Table P} {m n : ℕ}

def Pure (W : ℕ) (R : Table P) (G : Geometry K k) : Prop :=
  ∀ js, 2 ≤ js.length → Good W js → (∀ j ∈ js, j.s=∅ ∧ j.r=1) →
    R js = G.pureRow P js

omit [Fintype I] [DecidableEq I] in
theorem scalar_deg (i : Mon I) : deg (sourceKey i) = 1 := by
  simp [deg,sourceKey,Weight.deg]

omit [Fintype I] in
theorem scalar_wt (hW : 3 < W) (i : Mon I) : 1 ≤ Weight.wt W (sourceKey i) := by
  have hi := i.property
  have h := mul_le_mul_of_nonneg_left (show (3:ℤ) ≤ i.val.degree by omega)
    (show 0 ≤ (W:ℤ)-1 by omega)
  simp [sourceKey,Weight.wt,Weight.weight,Weight.theta,Weight.eta]
  omega

omit [Fintype I] in
theorem over_band (W r : ℕ) (L : List (Mon I)) :
    ∃ m : ℕ, r ≤ m ∧ ∀ i ∈ L, Weight.wt W (sourceKey i) ≤ (m:ℤ) := by
  induction L with
  | nil => exact ⟨r,le_rfl,by simp⟩
  | cons i L ih =>
    obtain ⟨m,hm,h⟩ := ih
    refine ⟨max m (Weight.wt W (sourceKey i)).toNat,by omega,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with e | e
    · subst j;omega
    have := h j e
    omega

omit [CharZero k] in
theorem all_terms (hW : 3 < W) (hw : 1 < W) (r : ℕ) (L : List (Term K P)) :
    ∃ m : ℕ, r ≤ m ∧ ∀ t ∈ L, ∀ j ∈ t.labels.map sourceKey, j ∈ keys I hw 1 m := by
  obtain ⟨m,hm,h⟩ := over_band W r (L.flatMap (fun t => t.labels))
  refine ⟨m,hm,?_⟩
  intro t ht j hj
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
  exact mem_keys.mpr ⟨scalar_deg i,scalar_wt hW i,h i (List.mem_flatMap.mpr ⟨t,ht,hi⟩)⟩

theorem Pure.quad_row (h : Pure W R G) (hw : 1 < W) (g : Certified W R)
    (f : MvPowerSeries I k) (hn : 2 ≤ n) (w : List (E P))
    (hm : cutoff I W 1 w.length ≤ m) :
    (series hw g).U (List.replicate n (1,Weight.source f)) w =
      (n.factorial:k) • quad (keys I hw 1 m) (Weight.source f) n (fun js =>
        lift false P.g P.g 1 (fun v => Graph.correction (G.pureTerms P js v.length) v) w) := by
  rw [repeat_quad hw _ g n w hm,← map_smul]
  apply quad_congr
  intro js hj hjs
  have hg : Good W js := fun i hi => (mem_keys.mp (hjs i hi).1).2.1
  have hu : ∀ j ∈ js, j.s=∅ ∧ j.r=1 := by
    intro i hi
    have a := (Weight.source_nonzero f i).mp (hjs i hi).2
    exact ⟨a.1,a.2.1⟩
  rw [h js (by omega) hg hu,Geometry.pureRow,Pi.smul_apply,hj]
  rfl

#print axioms scalar_deg
#print axioms scalar_wt
#print axioms over_band
#print axioms all_terms
#print axioms Pure.quad_row
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
