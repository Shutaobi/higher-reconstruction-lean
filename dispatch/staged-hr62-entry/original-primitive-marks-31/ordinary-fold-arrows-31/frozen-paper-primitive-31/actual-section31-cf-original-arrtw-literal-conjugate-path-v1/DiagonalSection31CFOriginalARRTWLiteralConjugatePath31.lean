import HigherReconstruction.DiagonalSection31CFOriginalARRTWLiteralLeafPath31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWConjugateEllipsoid31

/-! On every actual conjugation-invariant nested family, conjugating a
leaf conjugates its literal entire outer-to-inner chain. In particular
the lower chain is not an independently chosen sequence of scales. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
variable {b n : ℕ}

theorem cf31ARRTWOriginalLeafPath_conjugate31
    (F : Finset (Finset (CFDoubleLabels31 b n))) (i : CFDoubleLabels31 b n)
    (laminar : ∀ X ∈ F, ∀ Y ∈ F, X ⊆ Y ∨ Y ⊆ X ∨ Disjoint X Y)
    (hF : ∀ C : Finset (CFDoubleLabels31 b n),
      C.map (cf31ARRTWDoubledConjugate31 b n).toEmbedding ∈ F ↔ C ∈ F) :
    (cf31ARRTWOriginalLeafPath31 F i).map
        (fun C => C.map (cf31ARRTWDoubledConjugate31 b n).toEmbedding) =
      cf31ARRTWOriginalLeafPath31 F (cf31ARRTWDoubledConjugate31 b n i) := by
  classical
  let σ := (cf31ARRTWDoubledConjugate31 b n).toEmbedding
  let r : Finset (CFDoubleLabels31 b n) → Finset (CFDoubleLabels31 b n) → Prop :=
    fun C D => D ⊂ C
  have hσ (j : CFDoubleLabels31 b n) : σ (σ j) = j := by
    rcases j with j | (j | j) <;> rfl
  have hm (C : Finset (CFDoubleLabels31 b n)) : (C.map σ).map σ = C := by
    ext j
    constructor
    · intro hj
      obtain ⟨k,hk,e⟩ := Finset.mem_map.mp hj
      obtain ⟨l,hl,e'⟩ := Finset.mem_map.mp hk
      have eq : l = j := (hσ l).symm.trans ((congrArg σ e').trans e)
      rw [← eq]
      exact hl
    · intro hj
      exact Finset.mem_map.mpr ⟨σ j,Finset.mem_map.mpr ⟨j,hj,rfl⟩,hσ j⟩
  have hless {C D : Finset (CFDoubleLabels31 b n)} (h : D ⊂ C) :
      D.map σ ⊂ C.map σ := by
    obtain ⟨hsub,hne⟩ := ssubset_iff_subset_ne.mp h
    refine ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
    · intro j hj
      obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hj
      exact Finset.mem_map.mpr ⟨k,hsub hk,rfl⟩
    · intro e
      exact hne ((hm D).symm.trans ((congrArg (fun S => S.map σ) e).trans (hm C)))
  have h₁ : ((cf31ARRTWOriginalLeafPath31 F i).map (fun C => C.map σ)).Sorted r :=
    (show (cf31ARRTWOriginalLeafPath31 F i).Pairwise r from
      cf31ARRTWOriginalLeafPath_order31 F i laminar).map _ (fun _ _ h => hless h)
  have h₂ : (cf31ARRTWOriginalLeafPath31 F (σ i)).Sorted r :=
    cf31ARRTWOriginalLeafPath_order31 F (σ i) laminar
  letI : IsIrrefl (Finset (CFDoubleLabels31 b n)) r := ⟨fun C => lt_irrefl C⟩
  letI : IsAntisymm (Finset (CFDoubleLabels31 b n)) r :=
    ⟨fun _ _ e f => False.elim ((Finset.ssubset_def.mp e).2 (Finset.ssubset_def.mp f).1)⟩
  change ((cf31ARRTWOriginalLeafPath31 F i).map (fun C => C.map σ)) =
    cf31ARRTWOriginalLeafPath31 F (σ i)
  apply List.Sorted.eq_of_mem_iff h₁ h₂
  intro C
  constructor
  · intro h
    obtain ⟨E,hE,e⟩ := List.mem_map.mp h
    obtain ⟨hEF,hiE⟩ := (cf31ARRTWOriginalLeafPath_mem31 F i E).mp hE
    rw [← e]
    exact (cf31ARRTWOriginalLeafPath_mem31 F (σ i) (E.map σ)).mpr
      ⟨(hF E).mpr hEF,Finset.mem_map.mpr ⟨i,hiE,rfl⟩⟩
  · intro h
    obtain ⟨hCF,hiC⟩ := (cf31ARRTWOriginalLeafPath_mem31 F (σ i) C).mp h
    have hi : i ∈ C.map σ := Finset.mem_map.mpr ⟨σ i,hiC,hσ i⟩
    exact List.mem_map.mpr ⟨C.map σ,(cf31ARRTWOriginalLeafPath_mem31 F i (C.map σ)).mpr
      ⟨(hF C).mpr hCF,hi⟩,hm C⟩

#print axioms cf31ARRTWOriginalLeafPath_conjugate31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
