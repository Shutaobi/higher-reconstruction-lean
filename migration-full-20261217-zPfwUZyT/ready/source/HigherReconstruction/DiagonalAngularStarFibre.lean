import HigherReconstruction.DiagonalAngularStarLiteral
import HigherReconstruction.DiagonalAngularSlotOrientation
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

/- Occurrence-labelled permutations versus the actual ground-colour word.
   We retain the stabilizer of every repeated colour. -/
namespace Occurrence

variable {J C : Type} [Fintype J] [Fintype C] [DecidableEq C]
abbrev Lab (v w : J → C) := {π : Equiv.Perm J // v ∘ π = w}

def translate (v w : J → C) (a : Lab v w) : Lab v w ≃ Preserving v where
  toFun p := ⟨a.1.symm.trans p.1, fun j => by
    have e := congrFun (p.2.trans a.2.symm) (a.1.symm j)
    simpa only [Function.comp_apply,Equiv.trans_apply,Equiv.apply_symm_apply] using e⟩
  invFun u := ⟨a.1.trans u.1, funext fun j => (u.2 (a.1 j)).trans (congrFun a.2 j)⟩
  left_inv p := by
    apply Subtype.ext
    apply Equiv.ext
    intro j
    simp
  right_inv u := by
    apply Subtype.ext
    apply Equiv.ext
    intro j
    simp

def fibres (v w : J → C) (a : Lab v w) :
    Lab v w ≃ (∀ c, Equiv.Perm (Fiber v c)) :=
  (translate v w a).trans (colorEquiv v)

theorem cardinal (v w : J → C) (a : Lab v w) [Fintype (Lab v w)] :
    Fintype.card (Lab v w) = ∏ c : C, (countColor w c).factorial := by
  have h : countColor w = countColor v := a.2 ▸ countColor_rename v a.1
  rw [Fintype.card_congr (translate v w a),preserving_card,h]

omit [Fintype C] in
theorem list_count (f : J → C) (x : C) :
    ((Finset.univ : Finset J).toList.map f).count x =
      Fintype.card {j : J // f j = x} := by
  have h (l : List J) :
      (l.map f).count x = (l.map (fun y => if f y = x then (1:ℕ) else 0)).sum := by
    induction l with
    | nil => rfl
    | cons y l ih =>
      rw [List.map_cons,List.map_cons,List.count_cons,List.sum_cons,ih]
      by_cases e : f y = x <;> simp [e,add_comm]
  rw [h,← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset,
    ← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
  exact (Fintype.card_of_subtype _ (by intro j;simp)).symm

theorem words [DecidableEq J] (v w : J → C) (a : Lab v w) :
    ((Finset.univ : Finset (Equiv.Perm J)).toList.map
      (fun π : Equiv.Perm J => v ∘ π)).count w =
      ∏ c : C, (countColor w c).factorial := by
  rw [list_count]
  exact cardinal v w a

omit [CharZero k] in
theorem decorator_injective (a : ℤ) :
    Function.Injective (fun c : Fin n → Option I => decoration B c a) := by
  intro v w h
  simpa only [Tau.read_flags] using congrArg (Tau.flags B) h

omit [CharZero k] in
theorem stars_count (m : Cell I n) (w : Fin n → Option I) (a : ℤ)
    (h : countColor w = m.count) :
    (stars B m a).count (decoration B w a) = ∏ c : Option I, (countColor w c).factorial := by
  obtain ⟨π,hπ⟩ := m.permutes w h
  have e := words m.word w ⟨π,hπ.symm⟩
  let f := fun v : Fin n → Option I => decoration B v a
  let l := (Finset.univ : Finset (Equiv.Perm (Fin n))).toList.map
    (fun π : Equiv.Perm (Fin n) => m.word ∘ π)
  have el : stars B m a = l.map f := (List.map_map (f:=fun π : Equiv.Perm (Fin n) =>
    m.word ∘ π) (g:=f)).symm
  rw [el]
  exact (List.count_map_of_injective l f (decorator_injective B a) w).trans e

#print axioms fibres
#print axioms cardinal
#print axioms words
#print axioms stars_count
end Occurrence

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

