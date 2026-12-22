import HigherReconstruction.PaperJoins.Sec025COSOriginalPositivePathBarChain
/-! Append after the original positive-path reader. Genuine incidence of an
operation table supplies the two differential reads for the chain observer.
In particular no hypothesis identifies two whole signed differentials. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap PointRecovery.Morita
open scoped Classical BigOperators
variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ} {m : Ops k A}

private theorem positiveLetterSum21 {V : Type} [AddCommMonoid V] [Module k V]
    (T : (A →₀ k) →ₗ[k] V) (K : Submodule k V) (x : A →₀ k)
    (h : ∀ a ∈ x.support, T (Finsupp.single a 1) ∈ K) : T x ∈ K := by
  classical
  have total : (∑ a ∈ x.support, Finsupp.single a (x a)) = x := Finsupp.sum_single x
  have image : T x = ∑ a ∈ x.support, T (Finsupp.single a (x a)) :=
    (congrArg T total.symm).trans (map_sum T _ _)
  rw [image]
  apply K.sum_mem
  intro a ha
  have eqc : Finsupp.single a (x a) = x a • Finsupp.single a (1:k) := by
    simp
  rw [eqc,map_smul]
  exact K.smul_mem _ (h a ha)

private theorem positiveSiteSum21 {I V : Type} [AddCommMonoid V] [Module k V]
    (K : Submodule k V) (s : List I) (f : I → V) (h : ∀ z ∈ s, f z ∈ K) :
    (s.map f).sum ∈ K := by
  induction s with
  | nil => exact K.zero_mem
  | cons a l ih =>
    exact K.add_mem (h a (by simp)) (ih fun z hz => h z (List.mem_cons_of_mem _ hz))

/-- Genuine bar insertion for *any* endpoint-typed table lands in the same
positive bar Hom. The output word is L++a::R, so even a nullary insertion
would never introduce a spurious vertex/empty word. -/
theorem actualPositiveSignedBar_range21
    (typed : ∀ {w i j}, H.Path i j w → ∀ a ∈ (m w).support,
      H.source a = i ∧ H.target a = j)
    {i j : O} (x : OriginalPositivePath21 H i j) :
    insertionBar g (-m) (word x.val) ∈ LinearMap.range (originalPositiveIntoWords21 k H i j) := by
  let S := LinearMap.range (originalPositiveIntoWords21 k H i j)
  rw [signed_insert,LinearMap.neg_apply]
  apply S.neg_mem
  rw [insertionBar_word]
  apply positiveSiteSum21
  rintro ⟨L,V,R⟩ site
  have hw := x.property.1
  have full : H.Path i j (L ++ (V ++ R)) := by
    rw [←(mem_insertionSites.mp site).1] at hw
    simpa only [List.append_assoc] using hw
  obtain ⟨s,pL,pVR⟩ := cut full
  obtain ⟨t,pV,pR⟩ := cut pVR
  let T : Letters k A →ₗ[k] Words k A :=
    (BarMarked.rightMul (word (k:=k) R)).comp ((BarMarked.leftMul (word L)).comp letter)
  change koszulSign k (degree g L) • T (m V) ∈ S
  apply S.smul_mem
  apply positiveLetterSum21 T S (m V)
  intro a ha
  obtain ⟨hs,ht⟩ := typed pV a ha
  let z : OriginalPositivePath21 H i j :=
    ⟨L ++ a :: R,path_join pL (.cons hs ht pR),by simp⟩
  have rd : T (Finsupp.single a 1) = word z.val := by
    calc
      T (Finsupp.single a 1) = (word L * word [a]) * word R := by
        change (word L * letter (Finsupp.single a (1:k))) * word R = _
        rw [letter_single,one_smul]
      _ = word ((L ++ [a]) ++ R) :=
        (congrArg (fun y : Words k A => y * word R) (word_append L [a]).symm).trans
          (word_append (L ++ [a]) R).symm
      _ = word z.val := congrArg (word (k:=k)) (by simp [z,List.append_assoc])
  exact ⟨Finsupp.single z 1,(originalPositiveIntoWords_atom21 (k:=k) H i j z).trans rd.symm⟩

def actualPositiveSignedBar21 (H : Incidence A O) (g : A → ℤ) (m : Ops k A) (i j : O) :
    (OriginalPositivePath21 H i j →₀ k) →ₗ[k] (OriginalPositivePath21 H i j →₀ k) :=
  ((originalWordsOntoPositive21 k H i j).comp (insertionBar g (-m))).comp
    (originalPositiveIntoWords21 k H i j)

theorem actualPositiveSignedBar_read21
    (typed : ∀ {w i j}, H.Path i j w → ∀ a ∈ (m w).support,
      H.source a = i ∧ H.target a = j)
    {i j : O} (a : OriginalPositivePath21 H i j) :
    originalPositiveIntoWords21 k H i j (actualPositiveSignedBar21 H g m i j
      (Finsupp.single a 1)) = insertionBar g (-m) (word a.val) := by
  obtain ⟨v,hv⟩ := actualPositiveSignedBar_range21 (g:=g) typed a
  change originalPositiveIntoWords21 k H i j
    (originalWordsOntoPositive21 k H i j (insertionBar g (-m) (originalPositiveIntoWords21 k H i j
      (Finsupp.single a 1)))) = _
  rw [originalPositiveIntoWords_atom21,←hv]
  exact congrArg (originalPositiveIntoWords21 k H i j) (originalPositiveWords_leftInverse21 H i j v)

#print axioms actualPositiveSignedBar_range21
#print axioms actualPositiveSignedBar_read21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
end