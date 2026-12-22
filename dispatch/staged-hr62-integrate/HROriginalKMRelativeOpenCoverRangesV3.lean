import Mathlib.AlgebraicGeometry.OpenImmersion

/-! An actual local chart cover is the inverse image of its old
cover whenever its named pair overlaps are the same local pullbacks.
This derives the range equality from old cartesian pairs and joint
surjectivity, rather than assuming inverse-range chart identities. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMRelativeOpenCoverRanges

universe u v

private theorem range_iso_comp {X Y Z : Scheme.{u}} (e : X ≅ Y) (f : Y ⟶ Z) :
    Set.range (e.hom ≫ f).base = Set.range f.base := by
  ext x
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨e.hom.base y, by simpa only [Scheme.comp_base_apply] using hy⟩
  · rintro ⟨y, hy⟩
    have h : e.hom.base (e.inv.base y) = y := by
      simp only [← Scheme.comp_base_apply, Iso.inv_hom_id]
      rfl
    exact ⟨e.inv.base y, by rw [Scheme.comp_base_apply, h, hy]⟩

theorem range_real_left_pullback {P X Y Z : Scheme.{u}} {l : P ⟶ X} {r : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} [IsOpenImmersion g] (h : IsPullback l r f g) :
    Set.range l.base = f.base ⁻¹' Set.range g.base := by
  let e := h.isoPullback
  have he : e.hom ≫ pullback.fst f g = l := h.isoPullback_hom_fst
  rw [← he, range_iso_comp, IsOpenImmersion.range_pullback_fst_of_right]
  rfl

theorem open_real_left_pullback {P X Y Z : Scheme.{u}} {l : P ⟶ X} {r : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} [IsOpenImmersion g] (h : IsPullback l r f g) :
    IsOpenImmersion l := by
  rw [← h.isoPullback_hom_fst]
  infer_instance

structure Data (I : Type v) (X Y : Scheme.{u}) where
  oldChart : I → Scheme.{u}
  newChart : I → Scheme.{u}
  oldIncl : ∀ i, oldChart i ⟶ X
  newIncl : ∀ i, newChart i ⟶ Y
  oldIncl_open : ∀ i, IsOpenImmersion (oldIncl i)
  newIncl_open : ∀ i, IsOpenImmersion (newIncl i)
  localMap : ∀ i, newChart i ⟶ oldChart i
  globalMap : Y ⟶ X
  mapCommutes : ∀ i, newIncl i ≫ globalMap = localMap i ≫ oldIncl i
  coversNew : ∀ y : Y, ∃ (i : I) (z : newChart i), (newIncl i).base z = y
  oldPair : I → I → Scheme.{u}
  newPair : I → I → Scheme.{u}
  oldFst : ∀ i j, oldPair i j ⟶ oldChart i
  oldSnd : ∀ i j, oldPair i j ⟶ oldChart j
  newFst : ∀ i j, newPair i j ⟶ newChart i
  newSnd : ∀ i j, newPair i j ⟶ newChart j
  comparePair : ∀ i j, newPair i j ⟶ oldPair i j
  oldCartesian : ∀ i j, IsPullback (oldFst i j) (oldSnd i j) (oldIncl i) (oldIncl j)
  firstPairCartesian : ∀ i j, IsPullback (newFst i j) (comparePair i j) (localMap i) (oldFst i j)
  newAgrees : ∀ i j, newFst i j ≫ newIncl i = newSnd i j ≫ newIncl j

variable {I : Type v} {X Y : Scheme.{u}} (P : Data I X Y)

theorem Data.inverseRange (a : I) :
    Set.range (P.newIncl a).base = P.globalMap.base ⁻¹' Set.range (P.oldIncl a).base := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨(P.localMap a).base y, ?_⟩
    rw [← Scheme.comp_base_apply, ← P.mapCommutes a, Scheme.comp_base_apply]
  · intro hx
    obtain ⟨b, y, hy⟩ := P.coversNew x
    have hb : (P.oldIncl b).base ((P.localMap b).base y) = P.globalMap.base x := by
      rw [← Scheme.comp_base_apply, ← P.mapCommutes b, Scheme.comp_base_apply, hy]
    have hw : (P.localMap b).base y ∈ (P.oldIncl b).base ⁻¹' Set.range (P.oldIncl a).base := by
      change (P.oldIncl b).base ((P.localMap b).base y) ∈ Set.range (P.oldIncl a).base
      rw [hb]
      exact hx
    letI := P.oldIncl_open a
    have ho : (P.localMap b).base y ∈ Set.range (P.oldFst b a).base := by
      rw [range_real_left_pullback (P.oldCartesian b a)]
      exact hw
    letI : IsOpenImmersion (P.oldFst b a) := open_real_left_pullback (P.oldCartesian b a)
    have hnew : y ∈ Set.range (P.newFst b a).base := by
      rw [range_real_left_pullback (P.firstPairCartesian b a)]
      exact ho
    obtain ⟨z, hz⟩ := hnew
    refine ⟨(P.newSnd b a).base z, ?_⟩
    rw [← Scheme.comp_base_apply, ← P.newAgrees b a, Scheme.comp_base_apply, hz, hy]

#print axioms range_real_left_pullback
#print axioms open_real_left_pullback
#print axioms Data.inverseRange

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMRelativeOpenCoverRanges
