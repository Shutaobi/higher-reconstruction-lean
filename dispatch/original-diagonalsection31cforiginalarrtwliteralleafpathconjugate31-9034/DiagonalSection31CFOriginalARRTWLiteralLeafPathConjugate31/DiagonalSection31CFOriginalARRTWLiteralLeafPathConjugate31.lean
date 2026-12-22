import HigherReconstruction.DiagonalSection31CFOriginalARRTWCanonicalNestedConjugate31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWLiteralLeafPath31

/-! The ordering of the *literal* original leaf paths is preserved
by reflection. Both lists are decreasing by true subset inclusion;
membership and the involution identify them, not an equality of
abstract path lengths. This is needed for exact conjugate grafting. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

theorem cf31ARRTWOriginalLeafPath_conjugate31
    (F : Finset (Finset (CFDoubleLabels31 b n)))
    (invariant : ∀ S, S.map (cf31ARRTWDoubledConjugate31 b n).toEmbedding ∈ F ↔ S ∈ F)
    (laminar : ∀ X ∈ F, ∀ Y ∈ F, X ⊆ Y ∨ Y ⊆ X ∨ Disjoint X Y)
    (i : CFDoubleLabels31 b n) :
    let g := cf31ARRTWDoubledConjugate31 b n
    cf31ARRTWOriginalLeafPath31 F (g i) =
      (cf31ARRTWOriginalLeafPath31 F i).map (fun S => S.map g.toEmbedding) := by
  classical
  intro g
  let f := g.toEmbedding
  let m (S : Finset (CFDoubleLabels31 b n)) := S.map f
  let r (A B : Finset (CFDoubleLabels31 b n)) := B ⊂ A
  have mi (S : Finset (CFDoubleLabels31 b n)) : m (m S) = S :=
    cf31ARRTWDoubleConjugate_finset_involutive31 S
  have msub {A B : Finset (CFDoubleLabels31 b n)} (h : A ⊆ B) : m A ⊆ m B := by
    intro j hj
    obtain ⟨x,hx,e⟩ := Finset.mem_map.mp hj
    exact Finset.mem_map.mpr ⟨x,h hx,e⟩
  have mstrict (A B : Finset (CFDoubleLabels31 b n)) (h : r A B) : r (m A) (m B) := by
    obtain ⟨hsub,hne⟩ := ssubset_iff_subset_ne.mp h
    exact ssubset_iff_subset_ne.mpr ⟨msub hsub,fun e => hne (by
      simpa only [mi] using congrArg m e)⟩
  have hL : (cf31ARRTWOriginalLeafPath31 F (g i)).Sorted r :=
    cf31ARRTWOriginalLeafPath_order31 F (g i) laminar
  have hR : ((cf31ARRTWOriginalLeafPath31 F i).map m).Sorted r :=
    List.Pairwise.map m mstrict (cf31ARRTWOriginalLeafPath_order31 F i laminar)
  letI : IsIrrefl (Finset (CFDoubleLabels31 b n)) r := ⟨fun C => lt_irrefl C⟩
  letI : IsAntisymm (Finset (CFDoubleLabels31 b n)) r :=
    ⟨fun _ _ e h => False.elim ((Finset.ssubset_def.mp e).2 (Finset.ssubset_def.mp h).1)⟩
  apply List.Sorted.eq_of_mem_iff hL hR
  intro C
  rw [cf31ARRTWOriginalLeafPath_mem31]
  constructor
  · rintro ⟨hCF,hiC⟩
    have hC : m C ∈ F := (invariant C).mpr hCF
    have hi' : i ∈ m C := Finset.mem_map.mpr ⟨g i,hiC,cf31ARRTWDoubleConjugate_involutive31 i⟩
    exact List.mem_map.mpr ⟨m C,(cf31ARRTWOriginalLeafPath_mem31 F i (m C)).mpr ⟨hC,hi'⟩,mi C⟩
  · intro h
    obtain ⟨B,hB,e⟩ := List.mem_map.mp h
    obtain ⟨hBF,hiB⟩ := (cf31ARRTWOriginalLeafPath_mem31 F i B).mp hB
    subst C
    exact ⟨(invariant B).mpr hBF,Finset.mem_map.mpr ⟨i,hiB,rfl⟩⟩

#print axioms cf31ARRTWOriginalLeafPath_conjugate31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
