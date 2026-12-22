import HigherReconstruction.OddRoofCFRebase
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

namespace CFSource

open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open Weight (Labels eta theta aboveCount belowCount χ wedgeL blade contractL dL Grade Colour)

variable {i j t : Key I} {X Y : LP k I} {A B : ℤ}


def η (k I : Type) [Field k] [DecidableEq I] : LP k I :=
  blade {none} 1

def pickη (x : LP k I) : LP k I :=
  fun s => if none ∈ s then x s else 0

omit [Fintype I] in
theorem eta_colour (k I : Type) [Field k] [DecidableEq I] : Colour 1 (η k I) := by
  intro s hs
  have h : {none} = s := by
    by_contra h
    exact hs (if_neg h)
  rw [← h,card_singleton,Nat.cast_one]

omit [Fintype I] in
theorem pick_at (o : Labels I) (x : LP k I) :
    wedgeL o (η k I) (contractL o none x) = pickη x := by
  funext s
  rw [Weight.wedge_apply,HigherReconstruction.ContactFormal.Series.wedge]
  by_cases h : none ∈ s
  · rw [sum_eq_single_of_mem {none} (mem_powerset.mpr (singleton_subset_iff.mpr h))]
    · rw [η,Weight.blade_at,mul_one,Weight.contracted,sdiff_singleton_eq_erase,
        if_neg (notMem_erase _ _),insert_erase h]
      rw [pickη,if_pos h]
      have e : HigherReconstruction.ContactFormal.Series.cross (Weight.order o)
          {none} (s.erase none) = belowCount o none (s.erase none) := by
        rw [HigherReconstruction.ContactFormal.Series.cross,sum_singleton]
        rfl
      rw [e,Weight.sign_act k,Weight.sign_act k,smul_smul,Weight.sign_square,one_smul]
    intro a _ ne
    rw [η,Weight.blade,if_neg (Ne.symm ne),mul_zero,zero_mul]
  rw [pickη,if_neg h]
  apply sum_eq_zero
  intro a ha
  have hn : {none} ≠ a := by
    rintro rfl
    exact h (singleton_subset_iff.mp (mem_powerset.mp ha))
  rw [η,Weight.blade,if_neg hn,mul_zero,zero_mul]

omit [Fintype I] in
theorem erase_above (o : Labels I) (s : Finset (Option I)) :
    aboveCount o none (s.erase none) = aboveCount o none s := by
  rw [Weight.aboveCount,Weight.aboveCount]
  congr 1
  ext t
  rw [mem_filter,mem_erase,mem_filter]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h =>
    ⟨⟨fun e => (lt_irrefl _ (e ▸ h.2)),h.1⟩,h.2⟩⟩

omit [Fintype I] in
theorem moved_eta (o : Labels I) (s : Finset (Option I)) (x : La k I) (h : none ∈ s) :
    wedgeL o (blade (s.erase none) x) (η k I) =
      χ k (aboveCount o none s) • blade s x := by
  have hd : Disjoint (s.erase none) {none} := disjoint_singleton_right.mpr (notMem_erase _ _)
  rw [η,Weight.blade_pair,if_pos hd,union_singleton,insert_erase h,
    show ({none} : Finset (Option I)) = insert none ∅ by simp,
    Weight.cross_insert_right o _ (notMem_empty _),erase_above]
  have hz : HigherReconstruction.ContactFormal.Series.cross (Weight.order o) (s.erase none) ∅ = 0 :=
    by simp [HigherReconstruction.ContactFormal.Series.cross]
  rw [hz,add_zero,mul_one,Weight.sign_act k,Weight.blade_scale]

#print axioms eta_colour
#print axioms pick_at
#print axioms erase_above
#print axioms moved_eta
end CFSource
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
