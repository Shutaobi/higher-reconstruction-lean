import HigherReconstruction.PaperJoins.Sec025COSTrueBareCobarTwo
import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarFreeSquare21

/-! Relabel the actual bar on the selected alphabet. This does not change
the coefficient field, choose one unit, or assume a new Stasheff equation.
The ordered cuts fragment is component 12 of the colored dJ proof. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift.SelectedBarTransport21
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked HHBarMap

private def mapTwoIndices21 {A B : Type} (f : A → B) (p : List A × List A) : List B × List B :=
  (p.1.map f,p.2.map f)

private def mapThreeIndices21 {A B : Type} (f : A → B) (p : ThreePieces A) : ThreePieces B :=
  (p.1.map f,p.2.1.map f,p.2.2.map f)

private theorem splitsOnMapped21 {A B : Type} (f : A → B) (w : List A) :
    splits (w.map f) = (splits w).map (mapTwoIndices21 f) := by
  induction w with
  | nil => rfl
  | cons a s ih =>
    change ([],f a::s.map f)::((splits (s.map f)).map (fun (l,r) => (f a::l,r))) =
      ([],f a::s.map f)::(((splits s).map (fun (l,r) => (a::l,r))).map (mapTwoIndices21 f))
    apply congrArg (List.cons ([],f a::s.map f))
    rw [ih,List.map_map,List.map_map]
    apply congrArg (fun h => (splits s).map h)
    funext p
    cases p
    rfl

private def rowsForSplit21 {A : Type} (p : List A × List A) : List (ThreePieces A) :=
  ((splits p.2).filter (fun z => !z.1.isEmpty)).map (fun (v,r) => (p.1,v,r))

private theorem mappedInner21 {A B : Type} (f : A → B) (L : List A) (s : List (List A × List A)) :
    (((s.map (mapTwoIndices21 f)).filter (fun z => !z.1.isEmpty)).map
      (fun (v,r) => (L.map f,v,r))) =
    (((s.filter (fun z => !z.1.isEmpty)).map (fun (v,r) => (L,v,r))).map (mapThreeIndices21 f)) := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    obtain ⟨v,r⟩ := p
    cases v with
    | nil => exact ih
    | cons a v => exact congrArg (List.cons (L.map f,(a::v).map f,r.map f)) ih

private theorem insertionOnMapped21 {A B : Type} (f : A → B) (w : List A) :
    insertionSites (w.map f) = (insertionSites w).map (mapThreeIndices21 f) := by
  have row (p : List A × List A) : rowsForSplit21 (mapTwoIndices21 f p) =
      (rowsForSplit21 p).map (mapThreeIndices21 f) := by
    obtain ⟨l,r⟩ := p
    change (((splits (r.map f)).filter (fun z => !z.1.isEmpty)).map
      (fun (v,s) => (l.map f,v,s))) = _
    rw [splitsOnMapped21]
    exact mappedInner21 f l (splits r)
  have all (ps : List (List A × List A)) :
      ((ps.map (mapTwoIndices21 f)).flatMap rowsForSplit21) =
        (ps.flatMap rowsForSplit21).map (mapThreeIndices21 f) := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      change rowsForSplit21 (mapTwoIndices21 f p) ++ ((ps.map (mapTwoIndices21 f)).flatMap rowsForSplit21) =
        (rowsForSplit21 p ++ ps.flatMap rowsForSplit21).map (mapThreeIndices21 f)
      rw [List.map_append,row,ih]
  change (splits (w.map f)).flatMap rowsForSplit21 = ((splits w).flatMap rowsForSplit21).map _
  rw [splitsOnMapped21]
  exact all _


variable {k A B O : Type} [Field k]

def renameWords (k : Type) [Field k] {A B : Type} (e : A → B) : Words k A →ₗ[k] Words k B :=
  Finsupp.linearCombination k (fun w : FreeMonoid A => word ((FreeMonoid.toList w).map e))

private theorem renameWord21 (e : A → B) (w : List A) :
    renameWords k e (word w)=word (w.map e) := by
  change Finsupp.linearCombination k (fun p : FreeMonoid A => (word ((FreeMonoid.toList p).map e) : Words k B))
      (Finsupp.single (FreeMonoid.ofList w) 1) = _
  rw [Finsupp.linearCombination_single,one_smul]
  rfl

private theorem renameSandwich21 (e : A → B) (l r : List A) (v : Letters k A) :
    renameWords k e (word l * letter v * word r) =
      word (l.map e) * letter (Finsupp.mapDomain e v) * word (r.map e) := by
  let U : Letters k A →ₗ[k] Words k B :=
    (renameWords k e).comp ((BarMarked.rightMul (word (k:=k) r)).comp
      ((BarMarked.leftMul (word (k:=k) l)).comp letter))
  let V : Letters k A →ₗ[k] Words k B :=
    (BarMarked.rightMul (word (k:=k) (r.map e))).comp
      ((BarMarked.leftMul (word (k:=k) (l.map e))).comp
        (letter.comp (Finsupp.lmapDomain k k e)))
  change U v=V v
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | single a c =>
    change renameWords k e (word l * letter (Finsupp.single a c) * word r) =
      word (l.map e) * letter (Finsupp.mapDomain e (Finsupp.single a c)) * word (r.map e)
    simp only [Finsupp.mapDomain_single,letter_single,mul_smul_comm,smul_mul_assoc,map_smul,
      ← word_append,renameWord21,List.map_append,List.map_cons,List.map_nil]

private theorem degreeRenamed21 (e : A → B) (g : A → ℤ) (j : B → ℤ)
    (hj : ∀ a, j (e a)=g a) (w : List A) : degree j (w.map e)=degree g w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change j (e a) + degree j (w.map e) = g a + degree g w
    rw [hj,ih]

private theorem roundTrip21 (e : A ≃ B) (w : List A) : (w.map e).map e.symm=w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [List.map_cons,Equiv.symm_apply_apply,ih]

/-- A true linear intertwiner, on all of the word space, for the actual
signed insertion. In particular it can be used twice, not just on words. -/
theorem renameWords_insertion21 (e : A ≃ B) (g : A → ℤ) (j : B → ℤ)
    (hj : ∀ a, j (e a)=g a) (m : Ops k A) (z : Words k A) :
    let M : Ops k B := fun w => Finsupp.mapDomain e (m (w.map e.symm))
    insertionBar j M (renameWords k e z) = renameWords k e (insertionBar g m z) := by
  let M : Ops k B := fun w => Finsupp.mapDomain e (m (w.map e.symm))
  have site (l v r : List A) :
      insertAt j M (l.map e,v.map e,r.map e)=renameWords k e (insertAt g m (l,v,r)) := by
    have mid : M (v.map e)=Finsupp.mapDomain e (m v) := by
      change Finsupp.mapDomain e (m ((v.map e).map e.symm)) = _
      rw [roundTrip21 e]
    change koszulSign k (degree j (l.map e)) •
      (word (l.map e) * letter (M (v.map e)) * word (r.map e)) =
      renameWords k e (koszulSign k (degree g l) • (word l * letter (m v) * word r))
    rw [map_smul,degreeRenamed21 e g j hj,mid,renameSandwich21]
  have allWords (w : List A) : insertionBar j M (renameWords k e (word w)) =
      renameWords k e (insertionBar g m (word w)) := by
    simp only [renameWord21,insertionBar_word,insertionOnMapped21,map_list_sum,List.map_map]
    apply congrArg (fun f : ThreePieces A → Words k B => ((insertionSites w).map f).sum)
    funext p
    obtain ⟨l,v,r⟩ := p
    exact site l v r
  change insertionBar j M (renameWords k e z) = renameWords k e (insertionBar g m z)
  induction z using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | single w c =>
    have hw : (Finsupp.single w c : Words k A) = c • word (FreeMonoid.toList w) := by
      change Finsupp.single w c = c • Finsupp.single w (1:k)
      rw [Finsupp.smul_single']
      change Finsupp.single w c = Finsupp.single w (c*1)
      rw [mul_one]
    rw [hw]
    simp only [map_smul,allWords]

theorem minimal_degree_relabel21 (e : A ≃ B) (g : A → ℤ) (j : B → ℤ)
    (hj : ∀ a, j (e a)=g a) (m : Ops k A) (hm : ContactDescent.Small.Minimal g m) :
    ContactDescent.Small.Minimal j (fun w => Finsupp.mapDomain e (m (w.map e.symm))) := by
  classical
  let M : Ops k B := fun w => Finsupp.mapDomain e (m (w.map e.symm))
  have round (w : List B) : (w.map e.symm).map e = w := by
    induction w with
    | nil => rfl
    | cons a w ih => simp only [List.map_cons,Equiv.apply_symm_apply,ih]
  change ContactDescent.Small.Minimal j M
  refine ⟨?_,?_,?_,?_⟩
  · change Finsupp.mapDomain e (m []) = 0
    rw [hm.empty,Finsupp.mapDomain_zero]
  · intro b
    change Finsupp.mapDomain e (m [e.symm b]) = 0
    rw [hm.unary,Finsupp.mapDomain_zero]
  · intro w b hb
    change b ∈ (Finsupp.mapDomain e (m (w.map e.symm))).support at hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hb)
    calc
      j (e a)=g a := hj a
      _=degree g (w.map e.symm)+1 := hm.grade _ _ ha
      _=degree j w+1 := by rw [← degreeRenamed21 e g j hj (w.map e.symm),round]
  · intro w
    let x : Words k A := word (w.map e.symm)
    have hw : renameWords k e x=word w := (renameWord21 e (w.map e.symm)).trans (congrArg word (round w))
    have commute (z : Words k A) : insertionBar j M (renameWords k e z)=
        renameWords k e (insertionBar g m z) := renameWords_insertion21 e g j hj m z
    rw [←hw,commute,commute]
    exact (congrArg (renameWords k e) (hm.square (w.map e.symm))).trans (map_zero _)

/-- Precisely the operation table in the selected colored whole-Hom range
and ideal theorems. No global distinguished unit is required here. -/
theorem original_W_reindexed_minimal21 {H : Incidence A O} {g : A → ℤ} {u : O → A}
    {m : Ops k A} (W : Objectwise H g u m) :
    let J := fun n : ℤ => {a : A // g a=n-1}
    let e := originalCOSDegreeLabel21 g
    ContactDescent.Small.Minimal (susp J) (fun w => Finsupp.mapDomain e (m (w.map e.symm))) := by
  let J := fun n : ℤ => {a : A // g a=n-1}
  let e : A ≃ Sigma J := originalCOSDegreeLabel21 g
  have hd (a : A) : susp J (e a)=g a := by change g a+1-1=g a; omega
  exact minimal_degree_relabel21 e g (susp J) hd m W.minimal

theorem original_W_raw_square21 {H : Incidence A O} {g : A → ℤ} {u : O → A}
    {m : Ops k A} (W : Objectwise H g u m) :
    let J := fun n : ℤ => {a : A // g a=n-1}
    let e := originalCOSDegreeLabel21 g
    let M : Ops k (Sigma J) := fun w => Finsupp.mapDomain e (m (w.map e.symm))
    (rawCobDifferential21 M).comp (rawCobDifferential21 M)=0 :=
  rawCobDifferential_square21 _ (original_W_reindexed_minimal21 W)

#print axioms renameWords_insertion21
#print axioms original_W_reindexed_minimal21
#print axioms original_W_raw_square21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift.SelectedBarTransport21
end
