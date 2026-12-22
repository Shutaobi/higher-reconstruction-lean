import HigherReconstruction.DiagonalSection31CFOriginalARRTWCanonicalNestedFamily31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWCollisionChildConjugate31

/-! ARRTW §3.5 on the actual doubled labelled closure: the canonical
collision tree is invariant under the original involution, including
all retained radii's labels and all terminal singletons. This connects
the exact real chamber with the published invariant nested families;
it does not assert that all reflected coordinates are independent. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

theorem cf31ARRTWDoubleConjugate_involutive31 :
    Function.Involutive (cf31ARRTWDoubledConjugate31 b n) := by
  rintro (i | (i | j)) <;> rfl

theorem cf31ARRTWDoubleConjugate_finset_involutive31 :
    Function.Involutive (fun S : Finset (CFDoubleLabels31 b n) =>
      S.map (cf31ARRTWDoubledConjugate31 b n).toEmbedding) := by
  classical
  intro S
  let f := (cf31ARRTWDoubledConjugate31 b n).toEmbedding
  change (S.map f).map f = S
  ext j
  constructor
  · intro h
    obtain ⟨i,hi,e⟩ := Finset.mem_map.mp h
    obtain ⟨k,hk,d⟩ := Finset.mem_map.mp hi
    have eq : k = j := calc
      k = f (f k) := (cf31ARRTWDoubleConjugate_involutive31 k).symm
      _ = f i := congrArg f d
      _ = j := e
    exact eq ▸ hk
  · intro h
    exact Finset.mem_map.mpr ⟨f j,Finset.mem_map.mpr ⟨j,h,rfl⟩,
      cf31ARRTWDoubleConjugate_involutive31 j⟩

private theorem cf31ARRTWCollidesInto_conjugate31
    (w : CF31ARRTWEllipsoidProduct31 b n) (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 b n)
    (B S : CF31ARRTWRetainedSubset31 b n) (h : cf31ARRTWCollidesInto31 w B S) :
    let f := (cf31ARRTWDoubledConjugate31 b n).toEmbedding
    cf31ARRTWCollidesInto31 w (cf31ARRTWRetainedImage31 f B) (cf31ARRTWRetainedImage31 f S) := by
  intro f
  obtain ⟨i,hi⟩ := h
  let j : ↥(cf31ARRTWRetainedImage31 f B).val :=
    ⟨f i.val,Finset.mem_map.mpr ⟨i.val,i.property,rfl⟩⟩
  refine ⟨j,?_⟩
  exact (congrArg (fun T : Finset (CFDoubleLabels31 b n) => T.map f) hi).trans
    (cf31ARRTWCollisionChild_mapConjugate31 B i w hw)

private theorem cf31ARRTWDescends_conjugate31
    (w : CF31ARRTWEllipsoidProduct31 b n) (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 b n)
    {B S : CF31ARRTWRetainedSubset31 b n}
    (h : Relation.ReflTransGen (cf31ARRTWCollidesInto31 w) B S) :
    let f := (cf31ARRTWDoubledConjugate31 b n).toEmbedding
    Relation.ReflTransGen (cf31ARRTWCollidesInto31 w)
      (cf31ARRTWRetainedImage31 f B) (cf31ARRTWRetainedImage31 f S) := by
  intro f
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail A C _ hAC ih => exact ih.tail (cf31ARRTWCollidesInto_conjugate31 w hw A C hAC)

theorem cf31ARRTWCanonicalNestedFamily_conjugate31
    (w : CF31ARRTWEllipsoidProduct31 b n) (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 b n)
    (S : Finset (CFDoubleLabels31 b n)) :
    S.map (cf31ARRTWDoubledConjugate31 b n).toEmbedding ∈ cf31ARRTWCanonicalNestedFamily31 w ↔
      S ∈ cf31ARRTWCanonicalNestedFamily31 w := by
  classical
  let f := (cf31ARRTWDoubledConjugate31 b n).toEmbedding
  have hroot : cf31ARRTWRetainedImage31 f (cf31ARRTWWholeRetained31 b n) =
      cf31ARRTWWholeRetained31 b n := by
    apply Subtype.ext
    change (Finset.univ : Finset (CFDoubleLabels31 b n)).map f = Finset.univ
    apply Finset.eq_univ_of_forall
    intro j
    exact Finset.mem_map.mpr ⟨f j,Finset.mem_univ _,cf31ARRTWDoubleConjugate_involutive31 j⟩
  have step (T : Finset (CFDoubleLabels31 b n)) (hT : T ∈ cf31ARRTWCanonicalNestedFamily31 w) :
      T.map f ∈ cf31ARRTWCanonicalNestedFamily31 w := by
    unfold cf31ARRTWCanonicalNestedFamily31 at hT
    rcases (Finset.mem_filter.mp hT).2 with ⟨i,hi⟩ | ⟨C,hC,hreach⟩
    · rw [hi,Finset.map_singleton]
      exact cf31ARRTWCanonicalNestedFamily_singleton31 w (f i)
    · let J := cf31ARRTWRetainedImage31 f C
      have e : J.val = T.map f := congrArg (fun A : Finset (CFDoubleLabels31 b n) => A.map f) hC
      have h := cf31ARRTWDescends_conjugate31 w hw hreach
      change Relation.ReflTransGen (cf31ARRTWCollidesInto31 w)
        (cf31ARRTWRetainedImage31 f (cf31ARRTWWholeRetained31 b n)) J at h
      rw [hroot] at h
      exact e ▸ (cf31ARRTWCanonicalNestedFamily_memRetained31 w J).mpr h
  refine ⟨fun h => ?_,step S⟩
  have h' := step (S.map f) h
  have e : (S.map f).map f = S := cf31ARRTWDoubleConjugate_finset_involutive31 S
  exact e ▸ h'

#print axioms cf31ARRTWDoubleConjugate_finset_involutive31
#print axioms cf31ARRTWCanonicalNestedFamily_conjugate31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
