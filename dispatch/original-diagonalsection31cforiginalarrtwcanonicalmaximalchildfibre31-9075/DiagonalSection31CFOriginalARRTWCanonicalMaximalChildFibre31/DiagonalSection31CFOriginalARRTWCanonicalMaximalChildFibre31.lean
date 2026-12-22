import HigherReconstruction.DiagonalSection31CFOriginalARRTWCanonicalNestedReachIff31

/-! The actual maximal-child rule of ARRTW §3.1 is the true
equality fibre at a canonical point, including terminal singleton
leaves. This uses the canonical finite family already constructed,
not an abstract laminar family hypothesis. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

theorem cf31ARRTWCanonicalChild_memMaximal31 (w : CF31ARRTWEllipsoidProduct31 b n)
    (P : CF31ARRTWRetainedSubset31 b n) (hP : P.val ∈ cf31ARRTWCanonicalNestedFamily31 w)
    (i : ↥P.val) :
    cf31ARRTWCollisionChild31 w P i ∈ cf31ARRTWOriginalChildren31 (cf31ARRTWCanonicalNestedFamily31 w) P.val := by
  classical
  let S := cf31ARRTWCollisionChild31 w P i
  have hs : S ⊂ P.val := cf31ARRTWCollisionChild_ssubset31 w P i
  have hi : i.val ∈ S := (cf31ARRTWCollisionChild_mem31 w P i i).mpr rfl
  have hp := (cf31ARRTWCanonicalNestedFamily_memRetained31 w P).mp hP
  have inside : S ∈ cf31ARRTWCanonicalNestedFamily31 w := by
    by_cases h : 1 < S.card
    · let C : CF31ARRTWRetainedSubset31 b n := ⟨S,h⟩
      exact (cf31ARRTWCanonicalNestedFamily_memRetained31 w C).mpr (hp.tail ⟨i,rfl⟩)
    · have h₁ : S.card = 1 := by
        have hpos := Finset.card_pos.mpr ⟨i.val,hi⟩
        omega
      obtain ⟨j,e⟩ := Finset.card_eq_one.mp h₁
      rw [e]
      exact cf31ARRTWCanonicalNestedFamily_singleton31 w j
  refine (cf31ARRTWOriginalChildren_mem31 (cf31ARRTWCanonicalNestedFamily31 w) P.val S).mpr
    ⟨inside,hs,?_⟩
  intro D hD sD dP
  have hSD := (ssubset_iff_subset_ne.mp sD).1
  have hDP := (ssubset_iff_subset_ne.mp dP).1
  have neDP := (ssubset_iff_subset_ne.mp dP).2
  have hDn : 1 < D.card := by
    have h₁ := Finset.card_pos.mpr ⟨i.val,hi⟩
    have h₂ := Finset.card_lt_card sD
    omega
  let A : CF31ARRTWRetainedSubset31 b n := ⟨D,hDn⟩
  have hPA := (cf31ARRTWCanonicalNestedFamily_reaches_iff31 w P A hP hD).mpr hDP
  obtain ⟨T,hPT,_,hAT⟩ := cf31ARRTWCanonicalDescendant_firstChild31 w P A hPA
    (fun e => neDP (congrArg Subtype.val e))
  obtain ⟨j,hj⟩ := hPT
  have v := (cf31ARRTWCollisionChild_mem31 w P j i).mp (hj ▸ hAT (hSD hi))
  have e : T.val = S := hj.trans (cf31ARRTWCollisionChild_congr31 w P j i v.symm)
  exact (ssubset_iff_subset_ne.mp sD).2 (Finset.Subset.antisymm hSD (e ▸ hAT))

theorem cf31ARRTWCanonicalMaximalChild_eqFibre31
    (w : CF31ARRTWEllipsoidProduct31 b n) (P : CF31ARRTWRetainedSubset31 b n)
    (hP : P.val ∈ cf31ARRTWCanonicalNestedFamily31 w)
    (C : Finset (CFDoubleLabels31 b n))
    (hC : C ∈ cf31ARRTWOriginalChildren31 (cf31ARRTWCanonicalNestedFamily31 w) P.val)
    (hCn : C.Nonempty) : ∃ i : ↥P.val, C = cf31ARRTWCollisionChild31 w P i := by
  classical
  have h := (cf31ARRTWOriginalChildren_mem31 (cf31ARRTWCanonicalNestedFamily31 w) P.val C).mp hC
  have hCP := (ssubset_iff_subset_ne.mp h.2.1).1
  have neCP := (ssubset_iff_subset_ne.mp h.2.1).2
  obtain ⟨i,hi⟩ := hCn
  let I : ↥P.val := ⟨i,hCP hi⟩
  by_cases many : 1 < C.card
  · let B : CF31ARRTWRetainedSubset31 b n := ⟨C,many⟩
    have hPB := (cf31ARRTWCanonicalNestedFamily_reaches_iff31 w P B hP h.1).mpr hCP
    obtain ⟨T,hPT,_,hBT⟩ := cf31ARRTWCanonicalDescendant_firstChild31 w P B hPB
      (fun e => neCP (congrArg Subtype.val e))
    obtain ⟨j,hj⟩ := hPT
    have hT := cf31ARRTWCanonicalChild_memMaximal31 w P hP j
    have hT' : T.val ∈ cf31ARRTWOriginalChildren31 (cf31ARRTWCanonicalNestedFamily31 w) P.val := hj.symm ▸ hT
    have t := (cf31ARRTWOriginalChildren_mem31 (cf31ARRTWCanonicalNestedFamily31 w) P.val T.val).mp hT'
    have eq : C = T.val := by
      by_contra ne
      exact (h.2.2 T.val t.1 (ssubset_iff_subset_ne.mpr ⟨hBT,ne⟩)) t.2.1
    exact ⟨j,eq.trans hj⟩
  · let S := cf31ARRTWCollisionChild31 w P I
    have hS := (cf31ARRTWOriginalChildren_mem31 (cf31ARRTWCanonicalNestedFamily31 w) P.val S).mp
      (cf31ARRTWCanonicalChild_memMaximal31 w P hP I)
    have nc : C.card = 1 := by have hpos := Finset.card_pos.mpr ⟨i,hi⟩; omega
    have e : C = {i} :=
      (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hi) (by rw [nc,Finset.card_singleton])).symm
    have hs : C ⊆ S := by
      rw [e]
      exact Finset.singleton_subset_iff.mpr ((cf31ARRTWCollisionChild_mem31 w P I I).mpr rfl)
    have eq : C = S := by
      by_contra ne
      exact (h.2.2 S hS.1 (ssubset_iff_subset_ne.mpr ⟨hs,ne⟩)) hS.2.1
    exact ⟨I,eq⟩

#print axioms cf31ARRTWCanonicalChild_memMaximal31
#print axioms cf31ARRTWCanonicalMaximalChild_eqFibre31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
