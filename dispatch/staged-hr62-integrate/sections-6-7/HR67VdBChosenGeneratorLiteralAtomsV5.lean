import HigherReconstruction.HR67VdBChosenEtaCornerMomentCoefficients

/-! Promote the actual chosen forward/opposite-dual finite coordinates
to single native path atoms. The off-corner reads are checked on the
same dependent label Sigma i j rather than by choosing a new alphabet. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient Literal
open scoped Classical

universe u
variable {k I J : Type u} [Field k]

theorem vdBNativeOneLetterInsert_single [DecidableEq J] (q : GradedQuiver I J) (a : J) :
    vdBNativeOneLetterInsert q (Pi.single a (1 : k)) = Literal.atom (q:=q) (q.src a) [a] := by
  funext p
  obtain ⟨i, w, hw⟩ := p
  cases w with
  | nil =>
      change 0 = (if i = q.src a ∧ ([] : List J) = [a] then (1 : k) else 0)
      simp
  | cons b t =>
      cases t with
      | nil =>
          have hi : q.src b = i := hw.1
          subst i
          have hleft : vdBNativeOneLetterInsert q (Pi.single a (1 : k))
                (⟨q.src b,[b],hw⟩ : q.Path) = (Pi.single a (1 : k) : J → k) b :=
            vdBNativeOneLetterInsert_projects q (Pi.single a (1 : k)) b
          rw [hleft, Literal.atom]
          by_cases h : b = a
          · subst b
            simp
          · simp [h]
      | cons c t =>
          have h0 : vdBNativeOneLetterInsert q (Pi.single a (1 : k))
              (⟨i,b :: c :: t,hw⟩ : q.Path) = 0 := rfl
          rw [h0, Literal.atom]
          simp

section Chosen
variable {B W V : I → I → Type u}
  [∀ i j, AddCommGroup (W i j)] [∀ i j, Module k (W i j)]
  [∀ i j, AddCommGroup (V i j)] [∀ i j, Module k (V i j)]
  (basis : ∀ i j, Module.Basis (B i j) k (W i j))
  (eta : ∀ i j, V i j ≃ₗ[k] (W i j →ₗ[k] k))

private theorem vdBChosenForwardArray_single (i j : I) (a : B i j) :
    vdBChosenFirstLetterArray basis eta (vdBChosenForwardGeneratorBlock basis i j a) =
      Pi.single (PCDual.GZ.original ⟨i,j,a⟩) (1 : k) := by
  funext l
  rcases l with ((v | v) | r)
  · rcases v with ⟨i', j', c⟩
    change (basis i' j').repr
        ((Pi.single i (Pi.single j (basis i j a)) : ∀ s t, W s t) i' j') c =
      (Pi.single (PCDual.GZ.original ⟨i,j,a⟩) (1 : k) :
        Letter I (VdBChosenArrowIndex B) → k) (PCDual.GZ.original ⟨i',j',c⟩)
    by_cases hi : i' = i
    · subst i'
      by_cases hj : j' = j
      · subst j'
        rw [Pi.single_eq_same, Pi.single_eq_same, Module.Basis.repr_self]
        by_cases ha : c = a
        · subst c
          simp
        · have hn : (PCDual.GZ.original ⟨i,j,c⟩ : Letter I (VdBChosenArrowIndex B)) ≠
              PCDual.GZ.original ⟨i,j,a⟩ := by
              simpa [PCDual.GZ.original] using ha
          simp [ha, hn]
      · have hn : (PCDual.GZ.original ⟨i,j',c⟩ : Letter I (VdBChosenArrowIndex B)) ≠
            PCDual.GZ.original ⟨i,j,a⟩ := by
            intro h
            exact hj (congrArg (fun t : VdBChosenArrowIndex B => t.2.1) (Sum.inl.inj (Sum.inl.inj h)))
        simp [hj, hn]
    · have hn : (PCDual.GZ.original ⟨i',j',c⟩ : Letter I (VdBChosenArrowIndex B)) ≠
          PCDual.GZ.original ⟨i,j,a⟩ := by
          intro h
          exact hi (congrArg (fun t : VdBChosenArrowIndex B => t.1) (Sum.inl.inj (Sum.inl.inj h)))
      simp [hi, hn]
  · change eta v.1 v.2.1 (0 : V v.1 v.2.1) (basis v.1 v.2.1 v.2.2) =
      (Pi.single (PCDual.GZ.original ⟨i,j,a⟩) (1 : k) :
        Letter I (VdBChosenArrowIndex B) → k) (PCDual.GZ.reverse v)
    simp [PCDual.GZ.original, PCDual.GZ.reverse]
  · change 0 = (Pi.single (PCDual.GZ.original ⟨i,j,a⟩) (1 : k) :
        Letter I (VdBChosenArrowIndex B) → k) (PCDual.GZ.time r)
    simp [PCDual.GZ.original, PCDual.GZ.time]

private theorem vdBChosenReverseArray_single (i j : I) (a : B i j) :
    vdBChosenFirstLetterArray basis eta (vdBChosenReverseGeneratorBlock basis eta i j a) =
      Pi.single (PCDual.GZ.reverse ⟨i,j,a⟩) (1 : k) := by
  funext l
  rcases l with ((v | v) | r)
  · change (basis v.1 v.2.1).repr (0 : W v.1 v.2.1) v.2.2 =
      (Pi.single (PCDual.GZ.reverse ⟨i,j,a⟩) (1 : k) :
        Letter I (VdBChosenArrowIndex B) → k) (PCDual.GZ.original v)
    simp [PCDual.GZ.original, PCDual.GZ.reverse]
  · rcases v with ⟨i', j', c⟩
    change eta i' j'
        ((Pi.single i (Pi.single j (vdBChosenOppositeDual (basis i j) (eta i j) a)) :
          ∀ s t, V s t) i' j') (basis i' j' c) =
      (Pi.single (PCDual.GZ.reverse ⟨i,j,a⟩) (1 : k) :
        Letter I (VdBChosenArrowIndex B) → k) (PCDual.GZ.reverse ⟨i',j',c⟩)
    by_cases hi : i' = i
    · subst i'
      by_cases hj : j' = j
      · subst j'
        rw [Pi.single_eq_same, Pi.single_eq_same, vdBChosenOppositeDual_pair]
        by_cases ha : c = a
        · subst c
          simp
        · have hn : (PCDual.GZ.reverse ⟨i,j,c⟩ : Letter I (VdBChosenArrowIndex B)) ≠
              PCDual.GZ.reverse ⟨i,j,a⟩ := by
              simpa [PCDual.GZ.reverse] using ha
          simp [Ne.symm ha, hn]
      · have hn : (PCDual.GZ.reverse ⟨i,j',c⟩ : Letter I (VdBChosenArrowIndex B)) ≠
            PCDual.GZ.reverse ⟨i,j,a⟩ := by
            intro h
            exact hj (congrArg (fun t : VdBChosenArrowIndex B => t.2.1) (Sum.inr.inj (Sum.inl.inj h)))
        simp [hj, hn]
    · have hn : (PCDual.GZ.reverse ⟨i',j',c⟩ : Letter I (VdBChosenArrowIndex B)) ≠
          PCDual.GZ.reverse ⟨i,j,a⟩ := by
          intro h
          exact hi (congrArg (fun t : VdBChosenArrowIndex B => t.1) (Sum.inr.inj (Sum.inl.inj h)))
      simp [hi, hn]
  · change 0 = (Pi.single (PCDual.GZ.reverse ⟨i,j,a⟩) (1 : k) :
        Letter I (VdBChosenArrowIndex B) → k) (PCDual.GZ.time r)
    simp [PCDual.GZ.reverse, PCDual.GZ.time]

theorem vdBChosenNativeForwardGenerator_atom (i j : I) (a : B i j) :
    vdBChosenNativeGeneratorMap basis eta (vdBChosenForwardGeneratorBlock basis i j a) =
      Literal.atom (q:=PCDual.GZ.gamma (vdBChosenQuiver B)) i [PCDual.GZ.original ⟨i,j,a⟩] := by
  change vdBNativeOneLetterInsert (PCDual.GZ.gamma (vdBChosenQuiver B))
    (vdBChosenFirstLetterArray basis eta (vdBChosenForwardGeneratorBlock basis i j a)) = _
  rw [vdBChosenForwardArray_single]
  exact vdBNativeOneLetterInsert_single (k:=k) (PCDual.GZ.gamma (vdBChosenQuiver B))
    (PCDual.GZ.original ⟨i,j,a⟩)

theorem vdBChosenNativeReverseGenerator_atom (i j : I) (a : B i j) :
    vdBChosenNativeGeneratorMap basis eta (vdBChosenReverseGeneratorBlock basis eta i j a) =
      Literal.atom (q:=PCDual.GZ.gamma (vdBChosenQuiver B)) j [PCDual.GZ.reverse ⟨i,j,a⟩] := by
  change vdBNativeOneLetterInsert (PCDual.GZ.gamma (vdBChosenQuiver B))
    (vdBChosenFirstLetterArray basis eta (vdBChosenReverseGeneratorBlock basis eta i j a)) = _
  rw [vdBChosenReverseArray_single]
  exact vdBNativeOneLetterInsert_single (k:=k) (PCDual.GZ.gamma (vdBChosenQuiver B))
    (PCDual.GZ.reverse ⟨i,j,a⟩)

end Chosen

#print axioms vdBNativeOneLetterInsert_single
#print axioms vdBChosenNativeForwardGenerator_atom
#print axioms vdBChosenNativeReverseGenerator_atom
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
