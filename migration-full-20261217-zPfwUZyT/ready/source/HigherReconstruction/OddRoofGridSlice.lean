import HigherReconstruction.OddRoofGridDensity
/-! The binary source contribution has a finite, exact expansion
in the sum degree and sum weight. The finite set is independent of
the output word; no continuity premise is used in this expansion. -/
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

variable (hw : 1 < W)

def lane (I : Type) [Fintype I] [DecidableEq I] (hw : 1 < W) (p r : ℤ) : Finset (Key I) :=
  (Set.finite_coe_iff.mp (Weight.finite_keys (I:=I) (d:=p) (c:=r) hw)).toFinset

theorem lane_iff : j ∈ lane I hw p r ↔ deg j=p ∧ Weight.wt W j=r :=
  Set.Finite.mem_toFinset _

omit [Fintype I] in
theorem unit_slice (W : ℕ) (k : Type) [Field k] (j : Key I) :
    Cut.keyAtom j (1:k) ∈ Weight.slice k I W (deg j) (Weight.wt W j) := by
  intro i hi
  rw [Cut.entry_keyAtom,if_neg (show i ≠ j from fun e => hi (e.symm ▸ ⟨rfl,rfl⟩))]

theorem exact_expansion (h : x ∈ Weight.slice k I W p r) :
    x = ∑ i ∈ lane I hw p r, Weight.entry i x • Cut.keyAtom i (1:k) := by
  apply Weight.ext
  intro i
  rw [map_sum]
  by_cases hi : i ∈ lane I hw p r
  · rw [sum_eq_single_of_mem i hi]
    · rw [map_smul,Cut.entry_keyAtom,if_pos rfl,smul_eq_mul,mul_one]
    intro j _ hj
    rw [map_smul,Cut.entry_keyAtom,if_neg (Ne.symm hj),smul_zero]
  rw [h i (mt (lane_iff hw).mpr hi)]
  symm
  apply sum_eq_zero
  intro j hj
  rw [map_smul,Cut.entry_keyAtom,if_neg (show i ≠ j from fun e => hi (e ▸ hj)),smul_zero]

def pair (o : Weight.Labels I) (k : Type) [Field k] (i j : Key I) :=
  (combine o (atom k i) (atom k j)).2

theorem pair_slice (o : Weight.Labels I) (k : Type) [Field k] (i j : Key I) :
    pair o k i j ∈ Weight.slice k I W (deg i+deg j) (Weight.wt W i + Weight.wt W j) :=
  Submodule.smul_mem _ _ (Weight.bracket_slice o (unit_slice W k i) (unit_slice W k j))

def reducePair (hw : 1 < W) (R : Table P) (o : Weight.Labels I) (i j : Key I)
    (ks : List (Key I)) : Arrays P :=
  ∑ t ∈ lane I hw (deg i+deg j) (Weight.wt W i + Weight.wt W j),
    Weight.entry t (pair o k i j) • R (t::ks)

variable [CharZero k] {R : Table P} (g : Certified W R)

theorem exact_pair (o : Weight.Labels I) {i j : Key I}
    (hi : 1 ≤ Weight.wt W i) (hj : 1 ≤ Weight.wt W j) (hk : Good W ks) :
    (series hw g).U (combine o (atom k i) (atom k j) :: letters k ks) =
      reducePair hw R o i j ks := by
  obtain ⟨L,hL⟩ := Probe.whole hw g [] (letters k ks) (deg i+deg j)
  have e : ∀ a, (series hw g).U ((deg i+deg j,a)::letters k ks) = L a := hL
  change (series hw g).U ((deg i+deg j,pair o k i j)::letters k ks) = _
  rw [e,exact_expansion hw (pair_slice (W:=W) o k i j),map_sum,reducePair]
  apply sum_congr rfl
  intro t ht
  obtain ⟨hd,ht'⟩ := (lane_iff hw).mp ht
  rw [map_smul,← e,← hd]
  apply congrArg (Weight.entry t (pair o k i j) • ·)
  exact recover hw g (js:=t::ks) (List.forall_mem_cons.mpr ⟨by omega,hk⟩)

#print axioms lane_iff
#print axioms exact_expansion
#print axioms pair_slice
#print axioms exact_pair
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
