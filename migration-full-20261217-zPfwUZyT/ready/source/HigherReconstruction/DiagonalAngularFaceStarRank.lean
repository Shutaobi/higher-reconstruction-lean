import HigherReconstruction.DiagonalAngularFaceStarDomain
import HigherReconstruction.DiagonalAngularFaceStarBlock
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.BarCoderivation
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.HHBarMap
open Weight.CellLink (key joint vector)
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 145000
universe z
variable {K : Type z} [Field K] {k I : Type} [Field k] [Fintype I] [DecidableEq I]
    [CharZero k] {n : ℕ} (B : Palette k I) (o : Weight.Labels I)

namespace StarCluster.Index
variable {m s l : ℕ} (C : Index m s l)

def first (hs : 0 < s) : Fin m := C.split.symm (.inl ⟨0,hs⟩)

theorem marked (hs : 0 < s) : C.collapse (C.first hs) = C.mark := by
  simp [collapse,first]

theorem before_forward (S : C.Sector) (hs : 0 < s) {i : Fin m} (h : i < C.first hs) :
    C.collapse i < C.mark := by
  have e := S i (C.first hs) h
  have f : C.split (C.first hs) = .inl ⟨0,hs⟩ := C.split.apply_symm_apply _
  cases z : C.split i with
  | inl i =>
    simp only [z,f] at e
    exact (Nat.not_lt_zero _ e).elim
  | inr i =>
    simpa only [z,f,C.marked hs] using e

theorem before_reverse (S : C.Sector) (hs : 0 < s) {i : Fin m} (h : C.collapse i < C.mark) :
    i < C.first hs := by
  rcases lt_trichotomy i (C.first hs) with a|a|a
  · exact a
  · subst i
    rw [C.marked hs] at h
    exact (lt_irrefl _ h).elim
  · have v := S (C.first hs) i a
    have f : C.split (C.first hs) = .inl ⟨0,hs⟩ := C.split.apply_symm_apply _
    cases z : C.split i with
    | inl u =>
      have g : C.collapse (C.split.symm (.inl u)) = C.mark := by simp [collapse]
      have k := C.split.symm_apply_apply i
      rw [z] at k
      rw [k] at g
      exact (lt_irrefl _ (g ▸ h)).elim
    | inr i =>
      simp only [f,z,C.marked hs] at v
      exact (lt_asymm h v).elim

theorem pick_collapse_before (hs : 0 < s) {i : Fin m}
    (h : C.collapse i < C.mark) : C.pick hs (C.collapse i) = i := by
  unfold pick
  cases z : C.split i with
  | inl u =>
    have g : C.collapse (C.split.symm (.inl u)) = C.mark := by simp [collapse]
    have k := C.split.symm_apply_apply i
    rw [z] at k
    rw [k] at g
    exact (lt_irrefl _ (g ▸ h)).elim
  | inr u =>
    simp only [collapse,z,Sum.elim_inr,Equiv.symm_apply_apply]
    exact (congrArg C.split.symm z).symm.trans (C.split.symm_apply_apply i)

def predecessors (S : C.Sector) (hs : 0 < s) :
    {i : Fin m // i < C.first hs} ≃ {j : Fin (l+1) // j < C.mark} where
  toFun i := ⟨C.collapse i.val,C.before_forward S hs i.property⟩
  invFun j := ⟨C.pick hs j.val,C.before_reverse S hs (by rw [C.collapse_pick]; exact j.property)⟩
  left_inv i := Subtype.ext (C.pick_collapse_before hs (C.before_forward S hs i.property))
  right_inv j := Subtype.ext (C.collapse_pick hs j.val)

def small {a : ℕ} (j : Fin a) : {i : Fin a // i < j} ≃ Fin j.val where
  toFun i := ⟨i.val.val,i.property⟩
  invFun i := ⟨⟨i.val,i.isLt.trans j.isLt⟩,i.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem mark_rank (S : C.Sector) (hs : 0 < s) : (C.first hs).val = C.mark.val := by
  have e := Fintype.card_congr
    (((small (C.first hs)).symm.trans (C.predecessors S hs)).trans (small C.mark))
  simpa using e

#print axioms predecessors
#print axioms mark_rank
end StarCluster.Index

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

