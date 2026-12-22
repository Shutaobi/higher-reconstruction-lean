import HigherReconstruction.PaperJoins.Sec025COSGenuineColoredUnitQuotient

/-! Exhaust the actual insertion/split lists at a *chosen occurrence*.
No decidable equality on colors and no uniqueness of the marked label
are assumed. The binary survivors carry the original source/target row. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}

private theorem cutAtMark21 {C : Type} (a : C) (L R P Q : List C)
    (eq : L++R=P++a::Q) :
    (∃ t, L=P++a::t ∧ Q=t++R) ∨ (∃ t, R=t++a::Q ∧ P=L++t) := by
  induction L generalizing P with
  | nil => exact Or.inr ⟨P,eq,rfl⟩
  | cons b L ih =>
    cases P with
    | nil =>
      change b::(L++R)=a::Q at eq
      obtain ⟨h,k⟩ := List.cons.inj eq
      exact Or.inl ⟨L,congrArg (fun z => z::L) h,k.symm⟩
    | cons c P =>
      change b::(L++R)=c::(P++a::Q) at eq
      obtain ⟨h,k⟩ := List.cons.inj eq
      rcases ih (P:=P) k with ⟨t,ht,hr⟩ | ⟨t,ht,hp⟩
      · exact Or.inl ⟨t,congrArg₂ List.cons h ht,hr⟩
      · exact Or.inr ⟨t,ht,congrArg₂ List.cons h.symm hp⟩

private theorem twoAtMark21 {C : Type} (a : C) (P Q : List C)
    (two : (P++a::Q).length=2) :
    (P=[] ∧ ∃ b, Q=[b]) ∨ (Q=[] ∧ ∃ b, P=[b]) := by
  have n : P.length+Q.length=1 := by
    simp only [List.length_append,List.length_cons] at two
    omega
  cases P with
  | nil =>
    cases Q with
    | nil => simp at n
    | cons b q =>
      cases q with
      | nil => exact Or.inl ⟨rfl,b,rfl⟩
      | cons d t => simp only [List.length_nil,List.length_cons] at n; omega
  | cons b p =>
    cases p with
    | cons c q => simp only [List.length_cons] at n; omega
    | nil =>
      cases Q with
      | nil => exact Or.inr ⟨rfl,b,rfl⟩
      | cons c q => simp only [List.length_nil,List.length_cons] at n; omega

theorem actual_native_marked_insertion_cases21 (W : Objectwise H g u m) {i l j : O}
    (P Q : List A) (path : H.Path i l (P++u j::Q)) {L V R : List A}
    (site : (L,V,R) ∈ insertionSites (P++u j::Q)) :
    (∃ t, L=P++u j::t ∧ Q=t++(V++R)) ∨
    (∃ t, R=t++u j::Q ∧ P=(L++V)++t) ∨
    m V=0 ∨
    (∃ b, V=[u j,b] ∧ P=L ∧ Q=b::R ∧ H.source b=j ∧
      m V=Finsupp.single b (-1:k)) ∨
    (∃ a, V=[a,u j] ∧ P=L++[a] ∧ Q=R ∧ H.target a=j ∧
      m V=Finsupp.single a (koszulSign k (g a))) := by
  have ew : L++(V++R)=P++u j::Q := by simpa only [List.append_assoc] using (mem_insertionSites.mp site).1
  rcases cutAtMark21 (u j) L (V++R) P Q ew with h | ⟨U,hr,hp⟩
  · exact Or.inl h
  right
  rcases cutAtMark21 (u j) V R U Q hr with ⟨T,hV,hQ⟩ | ⟨T,hR,hU⟩
  · right
    by_cases two : V.length=2
    · right
      have all : H.Path i l (L++(V++R)) := ew.symm ▸ path
      obtain ⟨s,_,p'⟩ := cut all
      obtain ⟨t,mid,_⟩ := cut p'
      have n : (U++u j::T).length=2 := hV ▸ two
      rcases twoAtMark21 (u j) U T n with ⟨hU,b,hT⟩ | ⟨hT,a,hU⟩
      · subst U
        subst T
        have hv : V=[u j,b] := hV
        have p₂ : H.Path s t [u j,b] := hv ▸ mid
        have hsrc : H.source b=j := by
          cases p₂ with
          | cons _ hz rest =>
            cases rest with
            | cons hb _ _ => exact hb.trans (hz.symm.trans (W.unit_tgt j))
        refine Or.inl ⟨b,hv,?_,hQ,hsrc,?_⟩
        · simpa only [List.append_nil] using hp
        · rw [hv,←hsrc]
          exact W.lunit b
      · subst T
        subst U
        have hv : V=[a,u j] := hV
        have p₂ : H.Path s t [a,u j] := hv ▸ mid
        have htgt : H.target a=j := by
          cases p₂ with
          | cons _ ha rest =>
            cases rest with
            | cons hz _ _ => exact ha.trans (hz.symm.trans (W.unit_src j))
        refine Or.inr ⟨a,hv,hp,hQ,htgt,?_⟩
        rw [hv,←htgt]
        exact W.runit a
    · left
      apply W.vanish V _ two
      exact ⟨j,by rw [hV]; simp⟩
  · left
    refine ⟨T,hR,?_⟩
    exact hp.trans ((congrArg (fun x => L++x) hU).trans (List.append_assoc L V T).symm)

theorem actual_native_marked_split_cases21 {J : Type} (z : J) (P Q : List J) {L R : List J}
    (site : (L,R) ∈ splits (P++z::Q)) :
    (2≤L.length ∧ z∈L) ∨ (2≤R.length ∧ z∈R) ∨
      (P=[] ∧ L=[z] ∧ R=Q) ∨ (Q=[] ∧ R=[z] ∧ L=P) := by
  rcases cutAtMark21 z L R P Q (mem_splits.mp site) with ⟨T,hL,hQ⟩ | ⟨T,hR,hP⟩
  · by_cases h : 2≤L.length
    · exact Or.inl ⟨h,by simp [hL]⟩
    have n := congrArg List.length hL
    simp only [List.length_append,List.length_cons] at n
    have p : P=[] := by simpa using (show P.length=0 by omega)
    have t : T=[] := by simpa using (show T.length=0 by omega)
    subst P
    subst T
    exact Or.inr (Or.inr (Or.inl ⟨rfl,hL,hQ.symm⟩))
  · by_cases h : 2≤R.length
    · exact Or.inr (Or.inl ⟨h,by simp [hR]⟩)
    have n := congrArg List.length hR
    simp only [List.length_append,List.length_cons] at n
    have q : Q=[] := by simpa using (show Q.length=0 by omega)
    have t : T=[] := by simpa using (show T.length=0 by omega)
    subst Q
    subst T
    refine Or.inr (Or.inr (Or.inr ⟨rfl,hR,?_⟩))
    simpa only [List.append_nil] using hP.symm

#print axioms actual_native_marked_insertion_cases21
#print axioms actual_native_marked_split_cases21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
end