import HigherReconstruction.OddRoofGridVertex
/-! Adjacent symmetry of a table passes through each finite quadrature.
The swap reorders two independent finite sums; the sign is determined
by their fixed degrees and does not depend on powers inside a band. -/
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

variable {R S : Table P} {c : k} {m : ℕ} (hw : 1 < W)

def Flip (W : ℕ) (R : Table P) : Prop :=
  ∀ (js ks : List (Key I)) (i j : Key I),
    Good W (js++i::j::ks) → R (js++i::j::ks) =
      Weight.χ k ((deg i-1)*(deg j-1)) • R (js++j::i::ks)

theorem run_scale (u : Word k I)
    (h : ∀ ys, Good W ys → R (js++ys) = c • S (ks++ys)) :
    run hw m P u R js = c • run hw m P u S ks := by
  induction u generalizing js ks with
  | nil => simpa only [List.append_nil] using h [] (by simp [Good])
  | cons l u ih =>
    change (∑ i ∈ keys I hw l.1 m, Weight.entry i l.2 • run hw m P u R (js++[i])) =
      c • ∑ i ∈ keys I hw l.1 m, Weight.entry i l.2 • run hw m P u S (ks++[i])
    rw [smul_sum]
    apply sum_congr rfl
    intro i hi
    rw [smul_comm c]
    apply congrArg (Weight.entry i l.2 • ·)
    apply ih
    intro ys hy
    simp only [List.append_assoc,List.singleton_append]
    exact h (i::ys) (List.forall_mem_cons.mpr ⟨(mem_keys.mp hi).2.1,hy⟩)

theorem Flip.extend_suffix (h : Flip W R) (u : Word k I) (i j : Key I)
    (hs : Good W js) (hi : 1 ≤ Weight.wt W i) (hj : 1 ≤ Weight.wt W j) :
    run hw m P u R (js++[i]++[j]) =
      Weight.χ k ((deg i-1)*(deg j-1)) • run hw m P u R (js++[j]++[i]) := by
  apply run_scale
  intro ys hy
  simp only [List.append_assoc,List.singleton_append]
  apply h
  exact good_append.mpr ⟨hs,List.forall_mem_cons.mpr ⟨hi,List.forall_mem_cons.mpr ⟨hj,hy⟩⟩⟩

theorem Flip.adjacent (h : Flip W R) (a b : Letter k I) (v : Word k I) (hs : Good W js) :
    run hw m P (a::b::v) R js =
      Weight.χ k (shift a * shift b) • run hw m P (b::a::v) R js := by
  change (∑ i ∈ keys I hw a.1 m, Weight.entry i a.2 •
    ∑ j ∈ keys I hw b.1 m, Weight.entry j b.2 • run hw m P v R (js++[i]++[j])) =
    Weight.χ k (shift a * shift b) •
    ∑ j ∈ keys I hw b.1 m, Weight.entry j b.2 •
    ∑ i ∈ keys I hw a.1 m, Weight.entry i a.2 • run hw m P v R (js++[j]++[i])
  simp only [smul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro i hi
  have e := h.extend_suffix (m:=m) hw v i j hs (mem_keys.mp hi).2.1 (mem_keys.mp hj).2.1
  rw [(mem_keys.mp hi).1,(mem_keys.mp hj).1] at e
  rw [e,smul_comm (Weight.entry i a.2),smul_comm (Weight.χ k (shift a * shift b)),
    smul_comm (Weight.χ k (shift a * shift b))]
  rfl

#print axioms run_scale
#print axioms Flip.extend_suffix
#print axioms Flip.adjacent
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
