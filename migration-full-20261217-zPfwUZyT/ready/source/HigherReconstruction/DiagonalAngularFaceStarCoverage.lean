import HigherReconstruction.DiagonalAngularFaceStarDomain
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

private theorem small_all {T : Type*} [Fintype T] (u : T → K) (hu : ∀ i, 0 < u i) :
    ∃ d : K, 0 < d ∧ ∀ i, d ≤ u i := by
  let X : Finset K := insert 1 (Finset.univ.image u)
  have hn : X.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  refine ⟨X.min' hn,?_,fun i => Finset.min'_le _ _
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))⟩
  rcases Finset.mem_insert.mp (Finset.min'_mem X hn) with a|a
  · rw [a]
    exact zero_lt_one
  · obtain ⟨i,_,e⟩ := Finset.mem_image.mp a
    exact e ▸ hu i

private theorem small_slope {e d v : K} (he : 0 < e) 
    (h : e < d/(|v|+1)) : |e*v| < d := by
  have p : 0 < |v|+1 := by positivity
  rw [abs_mul,abs_of_pos he]
  exact (mul_lt_mul_of_pos_left (lt_add_of_pos_right |v| zero_lt_one) he).trans
    ((lt_div_iff₀ p).mp h)

/-- Every ordered product point approaches via an interval of genuine
ambient configurations. Independent outside aerials are preserved;
the scale is smaller than each exterior height and the relevant
left/right ordered ground gap divided by a slope bound. -/
theorem approaches (S : C.Sector) (y : Fin s → K) (hy : StrictMono y)
    (x : OpenChart K b (l+1)) :
    ∃ d : K, 0 < d ∧ ∀ e, 0 < e → e < d → ∃ U : OpenChart K (b+1) m,
      U.val = C.chart e y x.val := by
  let L := {p : (Fin m × Fin m) × (Fin s × Fin l) //
    p.1.1 < p.1.2 ∧ C.split p.1.1 = .inl p.2.1 ∧ C.split p.1.2 = .inr p.2.2}
  let R := {p : (Fin m × Fin m) × (Fin l × Fin s) //
    p.1.1 < p.1.2 ∧ C.split p.1.1 = .inr p.2.1 ∧ C.split p.1.2 = .inl p.2.2}
  let a (p : L) : K :=
    (x.val (.inr (C.quotient (.inr p.val.2.2))) - x.val (.inr C.mark)) / (|y p.val.2.1|+1)
  let z (p : R) : K :=
    (x.val (.inr C.mark) - x.val (.inr (C.quotient (.inr p.val.2.1)))) / (|y p.val.2.2|+1)
  have ha (p : L) : 0 < x.val (.inr (C.quotient (.inr p.val.2.2))) - x.val (.inr C.mark) := by
    apply sub_pos.mpr
    apply x.property.2.2
    have h := S p.val.1.1 p.val.1.2 p.property.1
    simpa [collapse,p.property.2.1,p.property.2.2] using h
  have hz (p : R) : 0 < x.val (.inr C.mark) - x.val (.inr (C.quotient (.inr p.val.2.1))) := by
    apply sub_pos.mpr
    apply x.property.2.2
    have h := S p.val.1.1 p.val.1.2 p.property.1
    simpa [collapse,p.property.2.1,p.property.2.2] using h
  let u : Fin (b+1) ⊕ (L ⊕ R) → K :=
    Sum.elim (fun i => (aerial x.val i).2) (Sum.elim a z)
  obtain ⟨d,hd,hbd⟩ := small_all u (by
    intro p
    rcases p with i|p
    · exact x.property.1 i
    · rcases p with p|p
      · exact div_pos (ha p) (by positivity)
      · exact div_pos (hz p) (by positivity))
  refine ⟨d,hd,fun e he hb => C.admissible S y hy x he (fun i => hb.trans_le (hbd (.inl i))) ?_ ?_⟩
  · intro i j h u v hi hj
    let p : L := ⟨((i,j),(u,v)),h,hi,hj⟩
    have v := small_slope he (hb.trans_le (hbd (.inr (.inl p))))
    have h' := (abs_lt.mp v).2
    dsimp [p] at h'
    linarith
  · intro i j h u v hi hj
    let p : R := ⟨((i,j),(u,v)),h,hi,hj⟩
    have v := small_slope he (hb.trans_le (hbd (.inr (.inr p))))
    have h' := (abs_lt.mp v).1
    dsimp [p] at h'
    linarith

#print axioms approaches
end StarCluster.Index

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

