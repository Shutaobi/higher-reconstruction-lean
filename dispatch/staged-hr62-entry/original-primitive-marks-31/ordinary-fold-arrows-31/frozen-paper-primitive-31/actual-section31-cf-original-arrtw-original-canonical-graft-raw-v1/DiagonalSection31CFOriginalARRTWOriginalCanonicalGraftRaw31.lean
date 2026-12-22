import HigherReconstruction.DiagonalSection31CFOriginalARRTWOriginalCanonicalGraftChamberNear31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWOriginalGraftedPointsConjugate31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWOpenDoubleReadConfig31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWActualCanonicalChildCenters31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWCanonicalChartRatiosNeighborhood31

/-! Exact raw opening of the actual doubled compact chart. Unlike the
given-chart installer, there is no input `raw` and no assertion
postulated about where reinsertion lands. Their actual positions
are exactly the literal labelled graft; positive internal radii,
mirrored node centres/radii, and same canonical centre parameters
suffice to land in the original ordered upper-half-plane configuration.
The given parameter functions are not a proof of chart surjectivity. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

theorem cf31ARRTWOriginalCanonicalGraftRaw_exists31 {k : WithTop ℕ∞}
    (w₀ : CF31ARRTWEllipsoidProduct31 b n) (hw₀ : w₀ ∈ cf31ARRTWOpenEllipsoidClosure31 b n)
    (N : Set (Chart ℝ b n)) (hN : IsOpen N) (y₀ : Chart ℝ b n) (hy₀ : y₀ ∈ N)
    (a : Finset (CFDoubleLabels31 b n) → CF31ARRTWGraftCoordinate31 b n)
    (smooth : ∀ T ∈ cf31ARRTWCanonicalNestedFamily31 w₀, ContDiffOn ℝ k (a T).1 N ∧ ContDiffOn ℝ k (a T).2 N)
    (means : ∀ (B : CF31ARRTWRetainedSubset31 b n) (_ : B.val ∈ cf31ARRTWCanonicalNestedFamily31 w₀)
      C (hC : C ∈ cf31ARRTWOriginalChildren31 (cf31ARRTWCanonicalNestedFamily31 w₀) B.val),
      (a C).1 y₀ = cf31ARRTWChildCenterIn31 B C
        (cf31ARRTWOriginalChildren_proper31 _ _ _ hC).2.1 w₀)
    (active : ∀ T ∈ cf31ARRTWCanonicalNestedFamily31 w₀, 1 < T.card →
      T ≠ Finset.univ → (a T).2 y₀ = 0)
    (mirror : ∀ y ∈ N, ∀ S ∈ cf31ARRTWCanonicalNestedFamily31 w₀,
      (a (S.map (cf31ARRTWDoubledConjugate31 b n).toEmbedding)).1 y = bar ((a S).1 y) ∧
      (a (S.map (cf31ARRTWDoubledConjugate31 b n).toEmbedding)).2 y = (a S).2 y) :
    ∃ O : Set (Chart ℝ b n), IsOpen O ∧ y₀ ∈ O ∧ O ⊆ N ∧
      ∀ y ∈ O, (∀ T ∈ cf31ARRTWCanonicalNestedFamily31 w₀, 0 < (a T).2 y) →
        ∃ u : CF31ARRTWOriginalOpenDouble31 b n,
          u.val = cf31ARRTWOriginalGraftedPoints31 (cf31ARRTWCanonicalNestedFamily31 w₀) a y := by
  classical
  let F := cf31ARRTWCanonicalNestedFamily31 w₀
  have laminar (X : Finset (CFDoubleLabels31 b n)) (hX : X ∈ F)
      (Y : Finset (CFDoubleLabels31 b n)) (hY : Y ∈ F) :
      X ⊆ Y ∨ Y ⊆ X ∨ Disjoint X Y := cf31ARRTWCanonicalNestedFamily_laminar31 w₀ X Y hX hY
  have speak (P : CF31ARRTWRetainedSubset31 b n) (hP : P.val ∈ F)
      (C D : Finset (CFDoubleLabels31 b n))
      (hC : C ∈ cf31ARRTWOriginalChildren31 F P.val) (hD : D ∈ cf31ARRTWOriginalChildren31 F P.val)
      (ne : C ≠ D) : (a C).1 y₀ ≠ (a D).1 y₀ := by
    have cne := cf31ARRTWCanonicalMaximalChild_nonempty31 w₀ P C hC
    have dne := cf31ARRTWCanonicalMaximalChild_nonempty31 w₀ P D hD
    obtain ⟨i,hi⟩ := cf31ARRTWCanonicalMaximalChild_eqFibre31 w₀ P hP C hC cne
    obtain ⟨j,hj⟩ := cf31ARRTWCanonicalMaximalChild_eqFibre31 w₀ P hP D hD dne
    have vne : (w₀ P).val i ≠ (w₀ P).val j :=
      fun h => ne (hi.trans ((cf31ARRTWCollisionChild_congr31 w₀ P i j h).trans hj.symm))
    rw [means P hP C hC,means P hP D hD]
    exact cf31ARRTWActualCanonicalChildCenters_ne31 w₀ P C D hC hD i j hi hj vne
  have apart (B : Finset (CFDoubleLabels31 b n)) (hB : B ∈ F)
      (C : Finset (CFDoubleLabels31 b n)) (hC : C ∈ cf31ARRTWOriginalChildren31 F B)
      (D : Finset (CFDoubleLabels31 b n)) (hD : D ∈ cf31ARRTWOriginalChildren31 F B)
      (ne : C ≠ D) : (a C).1 y₀ ≠ (a D).1 y₀ := by
    have hmany : 1 < B.card := by
      obtain ⟨_,hCB,_⟩ := (cf31ARRTWOriginalChildren_mem31 F B C).mp hC
      have hne : C.Nonempty := by
        have hm := (cf31ARRTWOriginalChildren_mem31 F B C).mp hC
        have hCF : C ∈ F := hm.1
        unfold F cf31ARRTWCanonicalNestedFamily31 at hCF
        rcases (Finset.mem_filter.mp hCF).2 with ⟨i,rfl⟩ | ⟨S,rfl,_⟩
        · exact ⟨i,Finset.mem_singleton_self _⟩
        · exact Finset.card_pos.mp (lt_trans Nat.zero_lt_one S.property)
      exact lt_of_le_of_lt (Finset.card_pos.mpr hne) (Finset.card_lt_card hCB)
    exact speak ⟨B,hmany⟩ hB C D hC hD ne
  obtain ⟨U,hU,hyU,hUN,hsep⟩ :=
    cf31ARRTWOriginalGraftedPoints_injectiveNear31 F (cf31ARRTWCanonicalNestedFamily_root31 w₀)
      (cf31ARRTWCanonicalNestedFamily_singleton31 w₀) laminar N hN y₀ hy₀ a smooth active apart
  obtain ⟨V,hV,hyV,_,horder⟩ :=
    cf31ARRTWOriginalCanonicalGraftChamberNear31 w₀ hw₀ N hN y₀ hy₀ a smooth means active
  refine ⟨U ∩ V,hU.inter hV,⟨hyU,hyV⟩,fun _ h => hUN h.1,?_⟩
  intro y hy hp
  let p := cf31ARRTWOriginalGraftedPoints31 F a y
  have hbar (i : CFDoubleLabels31 b n) : p (cf31ARRTWDoubledConjugate31 b n i) = bar (p i) :=
    cf31ARRTWOriginalGraftedPoints_conjugate31 F (cf31ARRTWCanonicalNestedFamily_conjugate31 w₀ hw₀)
      laminar a y (mirror y (hUN hy.1)) i
  obtain ⟨ha,hr⟩ := horder y hy.2 hp
  have height (i : Fin (b+1)) : 0 < (p (.inl i)).2 := by
    have e : (p (.inr (.inl i))).2 = -(p (.inl i)).2 := congrArg Prod.snd (hbar (.inl i))
    have h := ha i
    change (p (.inr (.inl i))).2 < (p (.inl i)).2 at h
    rw [e] at h
    by_contra! h'
    exact (not_lt_of_ge (h'.trans (neg_nonneg.mpr h'))) h
  exact ⟨⟨p,hsep y hy.1 hp,height,fun i => hbar (.inl i),
    cf31ARRTWOriginalGraftedPoints_groundHeight31 F a y hbar,hr⟩,rfl⟩

#print axioms cf31ARRTWOriginalCanonicalGraftRaw_exists31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
