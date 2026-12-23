import HigherReconstruction.PaperJoins.Sec031CF9ChosenPhysicalJointCoefficients
import HigherReconstruction.PaperJoins.Sec031CF9LiteralPBWOriginalArrivalWord

/-! Replace the receiving ground factors in an actual original term9.
The representative of the whole physical ground word is chosen before the
source keys, the frame, the colours, the arrival list and the measure. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
open HigherReconstruction.Characteristic.K.HExt HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart HigherReconstruction.HHBarMap
open HigherReconstruction.ContactFormal.OddLaurent
open PolyComparison PolyComparison.Flow Grid.CFSource
open scoped Classical
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 650000

private theorem CF9_chosen_column_incoming31 {b m : ℕ} (o : Weight.Labels I) (P : Palette k I)
    (j : Fin (b+1) → Weight.Key I) (w : Fin m → E P) (q : Index (profile j) m)
    (i : Fin m) (f : CF9PBW31 k I) (hf : CF9PBW_realize31 o f = P.basic (w i)) :
    Laurent.incoming P (P.basic (w i))
        ((arrival (frame q.val.1) (.inr i)).map fun e => (flag (q.val.2 e)).hit k) =
      CF9PBW_realize31 o (Finsupp.linearCombination k
        (fun p : ℕ × Finset I => CF9PBW_word31 k o
          ((arrival (frame q.val.1) (.inr i)).map q.val.2) p.1 p.2) f) := by
  have hn := NativeCFTargetWord31.original_term9_target_column o P j w q
    (0 : Option I → ℕ) (.inr i)
  have hp := CF9_paper_coordinates_original_word31 o P q.val.2
    (arrival (frame q.val.1) (.inr i)) (0 : Option I → ℕ) f
  rw [hf] at hp
  have e := congrArg (Relabel.project o) (hn.symm.trans hp)
  simpa only [Relabel.project_slot, if_pos rfl] using e

/-- Keep the original scalar, colours, vertex product order and all aerial
factors, replacing exactly the positive ground factors by literal PBW reads. -/
theorem CF9_chosen_PBW_actual_term9_31 {m : ℕ} (o : Weight.Labels I) (P : Palette k I)
    (w : Fin m → E P) (hw : ∀ i, 0 ≤ (w i).2) :
    ∃ F : Fin m → CF9PBW31 k I,
      (∀ i, CF9PBW_realize31 o (F i) = P.basic (w i)) ∧
      (∀ i p, p ∈ (F i).support →
        (p.1 : ℤ) = (w i).2 ∧ (p.2.card : ℤ) = Taylor.exterior P (w i)) ∧
      ∀ (b : ℕ) (j : Fin (b+1) → Weight.Key I) (q : Index (profile j) m)
        (K : Type) [Field K] [LinearOrder K] (v : Measure K k b m),
        let G := frame q.val.1
        let c := q.val.2
        let sc := v.weight G * ((Fintype.card (Choices G c) : k) *
          Weight.χ k (eulerMove o (profile j) + Unsuspend.tensorExponent G c (exactDegree P j w)))
        Unsuspend.term9 o P j w v q.val.1 c = sc • ((vertices b m).map (Sum.elim
          (fun a => Laurent.incoming P (sample o j w (.inl a))
            ((arrival G (.inl a)).map fun e => (flag (c e)).hit k))
          (fun i => CF9PBW_realize31 o (Finsupp.linearCombination k
            (fun p : ℕ × Finset I => CF9PBW_word31 k o
              ((arrival G (.inr i)).map c) p.1 p.2) (F i))))).prod := by
  classical
  choose F hF htags using fun i : Fin m =>
    CF9_chosen_physical_joint_coefficients31 o P (w i) (hw i)
  refine ⟨F, hF, htags, ?_⟩
  intro b j q K _ _ v
  let G := frame q.val.1
  let c := q.val.2
  let sc := v.weight G * ((Fintype.card (Choices G c) : k) *
    Weight.χ k (eulerMove o (profile j) + Unsuspend.tensorExponent G c (exactDegree P j w)))
  let h (t : Vertex b m) := Laurent.incoming P (sample o j w t)
    ((arrival G t).map fun e => (flag (c e)).hit k)
  let g (i : Fin m) := CF9PBW_realize31 o (Finsupp.linearCombination k
    (fun p : ℕ × Finset I => CF9PBW_word31 k o ((arrival G (.inr i)).map c) p.1 p.2) (F i))
  have hsplit : h = Sum.elim (fun a => h (.inl a)) g := by
    funext t
    cases t with
    | inl a => rfl
    | inr i => exact CF9_chosen_column_incoming31 o P j w q i (F i) (hF i)
  exact congrArg (fun z : Exterior k I => sc • z)
    (congrArg (fun f : Vertex b m → Exterior k I => ((vertices b m).map f).prod) hsplit)

#print axioms CF9_chosen_PBW_actual_term9_31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
end