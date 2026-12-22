import HigherReconstruction.DiagonalShiftRowsSelectedLHActualBinaryPerturbation21

/-! The original signed raw insertion on a true selected path still has
the same two endpoints. This is forward support, obtained from the
actual native Hom encoding at each insertion site. It is independent of
the raw square and cannot be inferred from the backward Reflects lemma. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open DiagonalTower DiagonalClasses DiagonalEnriched
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical TensorProduct

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T)

private theorem selectedLHActualSignedRawCorePath21 {i j : Slot.{0}} {w : List (Letter S)}
    (p : (inc S).Path i j w) :
    letter (-(raw S w)) ∈ Supported k ((inc S).Path i j) := by
  refine supported_imp (word_slot (-(raw S w))) ?_
  rintro _ ⟨a,ha,rfl⟩
  rw [Finsupp.support_neg] at ha
  obtain ⟨hi,hj⟩ := raw_incident S p a ha
  exact .cons hi hj (.nil _)

private theorem selectedLHActualSignedRawSumPath21 {i j : Slot.{0}}
    (l : List (Words k (Letter S)))
    (h : ∀ x ∈ l, x ∈ Supported k ((inc S).Path i j)) :
    l.sum ∈ Supported k ((inc S).Path i j) := by
  induction l with
  | nil => exact Submodule.zero_mem _
  | cons x l ih =>
      exact Submodule.add_mem _ (h x List.mem_cons_self)
        (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem selectedLHOriginalSignedRawBar_path21 {i j : Slot.{0}} {w : List (Letter S)}
    (p : (inc S).Path i j w) :
    insertionBar (g S) (-(raw S)) (word w) ∈ Supported k ((inc S).Path i j) := by
  rw [insertionBar_word]
  apply selectedLHActualSignedRawSumPath21 S
  intro x hx
  obtain ⟨⟨l,u,r⟩,site,rfl⟩ := List.mem_map.mp hx
  have fl := (mem_insertionSites.mp site).1
  have pAll : (inc S).Path i j (l++(u++r)) := by
    rw [← List.append_assoc]
    exact fl.symm ▸ p
  obtain ⟨a,pl,tail⟩ := Composable.cut (p:=l) (q:=u++r) pAll
  obtain ⟨b,pu,pr⟩ := Composable.cut (p:=u) (q:=r) tail
  have hl : word (k:=k) l ∈ Supported k ((inc S).Path i a) := supported_word pl
  have hu := selectedLHActualSignedRawCorePath21 S pu
  have hr : word (k:=k) r ∈ Supported k ((inc S).Path b j) := supported_word pr
  have mid : word (k:=k) l * letter (-(raw S u)) ∈
      Supported k ((inc S).Path i b) :=
    supported_mul hl hu (fun _ _ => path_join)
  change koszulSign k (degree (g S) l) • (word l * letter (-(raw S u)) * word r) ∈ _
  exact Submodule.smul_mem _ _ (supported_mul mid hr (fun _ _ => path_join))

#print axioms selectedLHOriginalSignedRawBar_path21
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
