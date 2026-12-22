import D5ActualCechZeroSlotReadback
import D5ActualCechDegreeZeroFaceEquality

/-! The genuine degree-zero kernel is glueable in the original
sheaf: δ₀ detects the two actual restriction values, and the actual
affine overlap upgrades equality on top sections to all its subopens. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X : Scheme.{u}} {m : ℕ} {U : Fin m → X.Opens} {T : X.Modules}

namespace NativeActualCechLocalizedFaces
variable (P : NativeActualCechLocalizedFaces U T)
variable {B : Type u} [CommRing B] (a : B →+* chartRing (⊤ : X.Opens))

theorem deltaZero_topOverlapSame :
    letI : ∀ s, Module B (NativeActualCechEndSlot U T s) := fun s =>
      nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) T
    ∀ (v : Slots (NativeActualCechEndSlot U T) 0)
      (p : ∀ s : Intersection m 0, AtlasLocalEnd T (nativeActualCechZeroOpen U s))
      (_same : ∀ s, v s = (p s).on (nativeActualCechZeroOpen U s) le_rfl)
      (_closed : delta (P.nonemptyRestrictions a).asStrict.edges 0 v = 0)
      (s t : Intersection m 0),
      (p s).on (nativeActualCechZeroOpen U s ⊓ nativeActualCechZeroOpen U t) inf_le_left =
        (p t).on (nativeActualCechZeroOpen U s ⊓ nativeActualCechZeroOpen U t) inf_le_right := by
  letI : ∀ s, Module B (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) T
  intro v p same closed s t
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
    have e₁ : HigherReconstruction.D5Contact.Formal.Geometry.Cech.face q qk = s₀ := by
      apply Subtype.ext
      change ({i,k} : Finset (Fin m)).erase k = {i}
      ext y
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hy, h⟩
        exact h.resolve_right hy
      · intro h
        exact ⟨fun e => hik (h.symm.trans e), Or.inl h⟩
    have e₂ : HigherReconstruction.D5Contact.Formal.Geometry.Cech.face q qi = t₀ := by
      apply Subtype.ext
      change ({i,k} : Finset (Fin m)).erase i = {k}
      ext y
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hy, h⟩
        exact h.resolve_left hy
      · intro h
        exact ⟨fun e => hik (e.symm.trans h), Or.inr h⟩
    have read := (deltaZero_iff_equalActualFaces (P.nonemptyRestrictions a).asStrict.edges v).mp
      closed q qk qi
    have eqOnPair : ∀ l : W ≤ nativeActualCechZeroOpen U (HigherReconstruction.D5Contact.Formal.Geometry.Cech.face q qk),
        ∀ r : W ≤ nativeActualCechZeroOpen U (HigherReconstruction.D5Contact.Formal.Geometry.Cech.face q qi),
        (p (HigherReconstruction.D5Contact.Formal.Geometry.Cech.face q qk)).on W l = (p (HigherReconstruction.D5Contact.Formal.Geometry.Cech.face q qi)).on W r := by
      intro l r
      exact (P.zeroFace_reads_atlasLocalEnd a v p same q qk).symm.trans
        (read.trans (P.zeroFace_reads_atlasLocalEnd a v p same q qi))
    let EqualRead (s t : Intersection m 0) : Prop :=
      ∀ l : W ≤ nativeActualCechZeroOpen U s, ∀ r : W ≤ nativeActualCechZeroOpen U t,
        (p s).on W l = (p t).on W r
    have leftRead : EqualRead s₀ (HigherReconstruction.D5Contact.Formal.Geometry.Cech.face q qi) :=
      e₁ ▸ (show EqualRead (HigherReconstruction.D5Contact.Formal.Geometry.Cech.face q qk)
        (HigherReconstruction.D5Contact.Formal.Geometry.Cech.face q qi) from eqOnPair)
    have eq₀ : EqualRead s₀ t₀ := e₂ ▸ leftRead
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
    have transport : ∀ V : X.Opens, V = W → ∀ l : V ≤ nativeActualCechZeroOpen U s₀,
        ∀ r : V ≤ nativeActualCechZeroOpen U t₀, (p s₀).on V l = (p t₀).on V r :=
      fun _ h => h.symm ▸ eq₀
    exact transport _ opensEq.symm inf_le_left inf_le_right

def globalEnd_onOriginalChart (V : X.Opens) (f : T ⟶ T) : AtlasLocalEnd T V where
  on W _ := evalLinear W T f
  natural W Z hz _ x := evalLinear_restrict W Z hz T f x

theorem deltaZero_existsUnique_globalEnd_of_actualLocalReads
    (cover : (⨆ i, U i) = ⊤)
    (overlap : ∀ s t : Intersection m 0,
      NativeOriginalAtlasOverlapData T (nativeActualCechZeroOpen U s) (nativeActualCechZeroOpen U t)) :
    letI : ∀ s, Module B (NativeActualCechEndSlot U T s) := fun s =>
      nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) T
    ∀ (v : Slots (NativeActualCechEndSlot U T) 0)
      (p : ∀ s : Intersection m 0, AtlasLocalEnd T (nativeActualCechZeroOpen U s))
      (_same : ∀ s, v s = (p s).on (nativeActualCechZeroOpen U s) le_rfl)
      (_closed : delta (P.nonemptyRestrictions a).asStrict.edges 0 v = 0),
      ∃! f : T ⟶ T, ∀ s, evalLinear (nativeActualCechZeroOpen U s) T f = v s := by
  letI : ∀ s, Module B (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) T
  intro v p same closed
  let L := nativeActualCechZeroOpen U
  obtain ⟨f, read, uniq⟩ := nativeActualAtlasEnd_existsUnique_from_overlapTopReads L
    (nativeActualCechZeroOpen_cover U cover) p overlap (P.deltaZero_topOverlapSame a v p same closed)
  refine ⟨f, ?_, ?_⟩
  · intro s
    apply LinearMap.ext
    intro x
    exact (read s (L s) le_rfl x).trans (LinearMap.congr_fun (same s).symm x)
  · intro g readG
    apply uniq g
    intro s W hw x
    let q := globalEnd_onOriginalChart (L s) g
    have atTop : ∀ l r : L s ≤ L s, q.on (L s) l = (p s).on (L s) r :=
      fun _ _ => (readG s).trans (same s)
    have atMeet : ∀ l r : L s ⊓ L s ≤ L s,
        q.on (L s ⊓ L s) l = (p s).on (L s ⊓ L s) r :=
      (inf_idem (L s)).symm ▸ atTop
    exact LinearMap.congr_fun ((overlap s s).agreeFromTop q (p s) (atMeet inf_le_left inf_le_right) W hw hw) x

#print axioms deltaZero_topOverlapSame
#print axioms globalEnd_onOriginalChart
#print axioms deltaZero_existsUnique_globalEnd_of_actualLocalReads
end NativeActualCechLocalizedFaces
end HigherReconstruction.D5ActualAffine
end
