import HigherReconstruction.HR67SameFCanonicalCechFrame
import D5ActualCechZeroSlotReadback
import D5ActualCechDegreeZeroFaceEquality

/-! The kernel of the existing signed degree-zero differential gives
equality of ordinary sections on the literal common opens of its
degree-zero slots. Unlike endomorphism descent, this does not require
affine overlap localization or a choice of local frames. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u

variable {X : Scheme.{u}} {R : CommRingCat.{u}} {m : ℕ}
  (f : X ⟶ Spec R) (U : Fin m → X.Opens) (T : X.Modules)

local notation "face₀" => HigherReconstruction.D5Contact.Formal.Geometry.Cech.face

theorem nativeSameFCechZeroFace_read (v : Slots (NativeSameFSectionSlot U T) 0)
    (q : Intersection m 1) (i : Face q.val) :
    letI : ∀ s, Module R (NativeSameFSectionSlot U T s) := nativeSameFSectionSlotModule f U T
    (nativeSameFCechSectionRestrictions f U T).asStrict.edges q.val i (v (face₀ q i)) =
      nativeActualSectionsRestriction (nativeActualCechZeroOpen U (face₀ q i))
        (nativeAtlasFiniteIntersection U q.val)
        (nativeAtlasFiniteIntersection_subset U (Finset.erase_subset i.val q.val)) T
        (v (face₀ q i)) := by
  letI : ∀ s, Module R (NativeSameFSectionSlot U T s) := nativeSameFSectionSlotModule f U T
  exact (nativeSameFCechSectionRestrictions f U T).original_delta_only_nonempty 0 v q i

theorem nativeSameFCechZeroOverlap :
    letI : ∀ s, Module R (NativeSameFSectionSlot U T s) := nativeSameFSectionSlotModule f U T
    ∀ (v : Slots (NativeSameFSectionSlot U T) 0),
      delta (nativeSameFCechSectionRestrictions f U T).asStrict.edges 0 v = 0 →
      ∀ s t : Intersection m 0,
        nativeActualSectionsRestriction (nativeActualCechZeroOpen U s)
            (nativeActualCechZeroOpen U s ⊓ nativeActualCechZeroOpen U t) inf_le_left T (v s) =
          nativeActualSectionsRestriction (nativeActualCechZeroOpen U t)
            (nativeActualCechZeroOpen U s ⊓ nativeActualCechZeroOpen U t) inf_le_right T (v t) := by
  letI : ∀ s, Module R (NativeSameFSectionSlot U T s) := nativeSameFSectionSlotModule f U T
  intro v closed s t
  classical
  rcases s with ⟨s, hs⟩
  rcases t with ⟨t, ht⟩
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (show s.card = 1 from hs)
  obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp (show t.card = 1 from ht)
  by_cases hik : i = k
  · subst k
    rfl
  · let s₀ : Intersection m 0 := ⟨{i}, hs⟩
    let t₀ : Intersection m 0 := ⟨{k}, ht⟩
    let q : Intersection m 1 := ⟨{i,k}, Finset.card_pair hik⟩
    let qi : Face q.val := ⟨i, by simp [q]⟩
    let qk : Face q.val := ⟨k, by simp [q]⟩
    let W := nativeAtlasFiniteIntersection U q.val
    have e₁ : face₀ q qk = s₀ := by
      apply Subtype.ext
      change ({i,k} : Finset (Fin m)).erase k = {i}
      ext y
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hy, h⟩
        exact h.resolve_right hy
      · intro h
        exact ⟨fun e => hik (h.symm.trans e), Or.inl h⟩
    have e₂ : face₀ q qi = t₀ := by
      apply Subtype.ext
      change ({i,k} : Finset (Fin m)).erase i = {k}
      ext y
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hy, h⟩
        exact h.resolve_left hy
      · intro h
        exact ⟨fun e => hik (e.symm.trans h), Or.inr h⟩
    have read := (deltaZero_iff_equalActualFaces
      (nativeSameFCechSectionRestrictions f U T).asStrict.edges v).mp closed q qk qi
    let EqualRead (a b : Intersection m 0) : Prop :=
      ∀ h : W ≤ nativeActualCechZeroOpen U a, ∀ h' : W ≤ nativeActualCechZeroOpen U b,
        nativeActualSectionsRestriction (nativeActualCechZeroOpen U a) W h T (v a) =
          nativeActualSectionsRestriction (nativeActualCechZeroOpen U b) W h' T (v b)
    have readPair : EqualRead (face₀ q qk) (face₀ q qi) := by
      intro _ _
      exact (nativeSameFCechZeroFace_read f U T v q qk).symm.trans
        (read.trans (nativeSameFCechZeroFace_read f U T v q qi))
    have readLeft : EqualRead s₀ (face₀ q qi) := e₁ ▸ readPair
    have readBoth : EqualRead s₀ t₀ := e₂ ▸ readLeft
    have opensEq : W = nativeActualCechZeroOpen U s₀ ⊓ nativeActualCechZeroOpen U t₀ := by
      change ({i,k} : Finset (Fin m)).inf U = ({i} : Finset (Fin m)).inf U ⊓ ({k} : Finset (Fin m)).inf U
      have e : ({i,k} : Finset (Fin m)) = {i} ∪ {k} := by
        ext y
        constructor
        · intro hy
          rcases Finset.mem_insert.mp hy with h | h
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_singleton.mpr h))
          · exact Finset.mem_union.mpr (Or.inr h)
        · intro hy
          rcases Finset.mem_union.mp hy with h | h
          · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp h))
          · exact Finset.mem_insert.mpr (Or.inr h)
      rw [e, Finset.inf_union]
    have transport : ∀ V : X.Opens, V = W →
        ∀ h : V ≤ nativeActualCechZeroOpen U s₀, ∀ h' : V ≤ nativeActualCechZeroOpen U t₀,
          nativeActualSectionsRestriction (nativeActualCechZeroOpen U s₀) V h T (v s₀) =
            nativeActualSectionsRestriction (nativeActualCechZeroOpen U t₀) V h' T (v t₀) :=
      fun _ h => h.symm ▸ readBoth
    exact transport _ opensEq.symm inf_le_left inf_le_right

#print axioms nativeSameFCechZeroFace_read
#print axioms nativeSameFCechZeroOverlap
end HigherReconstruction.D5ActualAffine
end
