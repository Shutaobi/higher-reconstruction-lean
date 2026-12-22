import HigherReconstruction.DiagonalNormalBigrade
/-! Graded normalized bar resolution of the ordinary diagonal.
All outer tensors are unrotated; k-linear maps are not required to be continuous. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open scoped TensorProduct
open Finset HigherReconstruction.ContactFormal.OddLaurent
    HigherReconstruction.ContactFormal.BarAdjacent
variable {k A : Type} [Field k] [Ring A] [Algebra k A] {n : ℕ}
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 125000

open HigherReconstruction.ContactFormal.HKR
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
variable {I : Type} [Fintype I] [DecidableEq I] [CharZero k]

namespace Small

omit [Fintype I] [DecidableEq I] [CharZero k] in
theorem inherited {X Y : Type} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (F : X →ₗ[k] Y) (G : ℤ → Submodule k Y) (H : ℤ → Submodule k X)
    (agree : ∀ p, H p = (G p).comap F)
    (inj : Function.Injective F) (h : iSupIndep G) (all : (⨆ p,H p)=⊤) :
    DirectSum.IsInternal H := by
  have dis : iSupIndep H := by
    intro p
    apply Submodule.disjoint_def.mpr
    intro z hz H'
    apply inj
    rw [map_zero]
    rw [agree] at hz
    apply Submodule.disjoint_def.mp (h p) (F z) hz
    have m : (⨆ q, ⨆ (_ : q ≠ p),H q) ≤
        (⨆ q, ⨆ (_ : q ≠ p),G q).comap F :=
      iSup_le fun q => iSup_le fun hq => (agree q).le.trans
        (Submodule.comap_mono (le_iSup_of_le q (le_iSup_of_le hq le_rfl)))
    exact m H'
  exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top dis all

set_option maxHeartbeats 1650000 in
theorem order_direct (n : ℕ) : DirectSum.IsInternal (order k I n) :=
  inherited (k:=k) (X:=ModuleAt k I n) (shuffle k I n) ((exteriorBar k I).grade n) (order k I n)
    (fun _ => rfl) (shuffle_injective (k:=k) (I:=I) n) ((exteriorBar k I).disjoint n) (order_exhaustive (k:=k) (I:=I) n)

theorem order_mult {p : ℤ} {z : ModuleAt k I 0} (hz : z ∈ order k I 0 p) :
    mult 0 z ∈ (exteriorBar k I).G p := by
  rw [← shuffle_augment]
  exact (exteriorBar k I).epsilon_grade hz

theorem order_left {p r : ℤ} {z : ModuleAt k I n} {a : Exterior k I}
    (ha : a ∈ (exteriorBar k I).G r) (hz : z ∈ order k I n p) :
    actL n a z ∈ order k I n (r+p) := by
  change compare (axis k) n (actL n a z) ∈ (exteriorBar k I).grade n (r+p)
  rw [compare_left]
  exact (exteriorBar k I).left_grade ha hz rfl

theorem order_right {p r : ℤ} {z : ModuleAt k I n} {a : Exterior k I}
    (ha : a ∈ (exteriorBar k I).G r) (hz : z ∈ order k I n p) :
    actR n a z ∈ order k I n (p+r) := by
  change compare (axis k) n (actR n a z) ∈ (exteriorBar k I).grade n (p+r)
  rw [compare_right]
  exact (exteriorBar k I).right_grade ha hz rfl

#print axioms order_direct
#print axioms order_mult
#print axioms order_left
#print axioms order_right
end Small
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
