import HigherReconstruction.DiagonalAngularFaceStarCluster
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
variable {m b s l : ℕ} (C : Index m s l)
variable [LinearOrder K] [IsStrictOrderedRing K]

/-- The original ground labels in the cluster form one increasing
block; after quotient they occupy exactly the marked ordered slot.
This avoids silently changing the chosen CF sector. -/
def Sector : Prop :=
  ∀ i j : Fin m, i < j →
    match C.split i,C.split j with
    | .inl u,.inl v => u < v
    | _,_ => C.collapse i < C.collapse j

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem moving_point (e : K) (y : Fin s → K) (x : Chart K b (l+1)) :
    aerial (C.chart e y x) moving = (x (.inr C.mark),e) := rfl

theorem embed_inj : Function.Injective (@embed b) := by
  intro i j h
  apply Fin.ext
  have e := congrArg Fin.val h
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [embed] at e ⊢
  all_goals omega

theorem aerial_cases (i : Fin (b+2)) :
    i = moving ∨ ∃ j : Fin (b+1), i = embed j := by
  cases i using Fin.cases with
  | zero => exact Or.inr ⟨0,rfl⟩
  | succ j =>
    cases j using Fin.cases with
    | zero => exact Or.inl rfl
    | succ j => exact Or.inr ⟨j.succ,rfl⟩

theorem admissible (sec : C.Sector) (y : Fin s → K) (hy : StrictMono y)
    (x : OpenChart K b (l+1)) {e : K} (he : 0 < e)
    (height : ∀ i, e < (aerial x.val i).2)
    (left : ∀ i j : Fin m, i < j → ∀ u v,
      C.split i = .inl u → C.split j = .inr v →
        x.val (.inr C.mark)+e*y u < x.val (.inr (C.quotient (.inr v))))
    (right : ∀ i j : Fin m, i < j → ∀ u v,
      C.split i = .inr u → C.split j = .inl v →
        x.val (.inr (C.quotient (.inr u))) < x.val (.inr C.mark)+e*y v) :
    ∃ U : OpenChart K (b+1) m, U.val = C.chart e y x.val := by
  refine ⟨⟨C.chart e y x.val,?_,?_,?_⟩,rfl⟩
  · intro i
    rcases aerial_cases i with rfl|⟨j,rfl⟩
    · exact he
    · simpa only [C.aerial_embed] using x.property.1 j
  · intro i j h
    rcases aerial_cases i with rfl|⟨k,rfl⟩ <;>
      rcases aerial_cases j with rfl|⟨l,rfl⟩
    · rfl
    · rw [C.moving_point,C.aerial_embed] at h
      exact ((height l).ne (congrArg Prod.snd h)).elim
    · rw [C.moving_point,C.aerial_embed] at h
      exact ((height k).ne (congrArg Prod.snd h).symm).elim
    · rw [C.aerial_embed,C.aerial_embed] at h
      exact congrArg embed (x.property.2.1 h)
  · intro i j hij
    have ord := sec i j hij
    cases hi : C.split i <;> cases hj : C.split j <;> simp only [hi,hj] at ord
    · simpa only [chart,hi,hj,Sum.elim_inl,add_lt_add_iff_left] using
        add_lt_add_left (mul_lt_mul_of_pos_left (hy ord) he) (x.val (.inr C.mark))
    · simpa only [chart,hi,hj,Sum.elim_inl,Sum.elim_inr] using left i j hij _ _ hi hj
    · simpa only [chart,hi,hj,Sum.elim_inl,Sum.elim_inr] using right i j hij _ _ hi hj
    · simpa only [chart,hi,hj,Sum.elim_inr] using
        x.property.2.2 (by simpa [collapse,hi,hj] using ord)

#print axioms embed_inj
#print axioms aerial_cases
#print axioms admissible
end StarCluster.Index

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

