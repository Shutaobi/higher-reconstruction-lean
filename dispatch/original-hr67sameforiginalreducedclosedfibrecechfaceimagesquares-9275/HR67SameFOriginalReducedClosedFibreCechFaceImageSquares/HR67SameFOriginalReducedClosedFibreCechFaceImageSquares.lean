import HigherReconstruction.HR67SameFOriginalReducedClosedFibreCechImageIso
import HigherReconstruction.HR67SameFOriginalReducedClosedFibreTripleRotateOverGlued

/-! The three original face morphisms are precisely the canonical
inclusions of their open images. The bc face is the existing cyclic
correction followed by the existing first projection of T_bca. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u

private theorem nativeSameFCechImage_le_of_face
    {A B G : Scheme.{u}} {p : A ⟶ G} {q : B ⟶ G} {U V : G.Opens}
    (hU : (U : Set G) = Set.range p.base) (hV : (V : Set G) = Set.range q.base)
    (d : A ⟶ B) (hd : d ≫ q = p) : U ≤ V := by
  change (U : Set G) ⊆ (V : Set G)
  rw [hU, hV]
  rintro x ⟨y, hy⟩
  exact ⟨d.base y, by rw [← Scheme.comp_base_apply, hd, hy]⟩

private theorem nativeSameFCechImage_face_square
    {A B G : Scheme.{u}} {p : A ⟶ G} {q : B ⟶ G} {U V : G.Opens}
    (eU : A ≅ (U : Scheme)) (eV : B ≅ (V : Scheme))
    (hU : eU.hom ≫ U.ι = p) (hV : eV.hom ≫ V.ι = q)
    (d : A ⟶ B) (hd : d ≫ q = p) (h : U ≤ V) :
    d ≫ eV.hom = eU.hom ≫ G.homOfLE h := by
  apply (cancel_mono V.ι).mp
  rw [Category.assoc, hV, hd, Category.assoc, Scheme.homOfLE_ι, hU]

variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (a b c : Fin (nativeSameFFiniteAffineSize X))

private theorem nativeSameFOriginalReducedCechFace_ab_overGlued :
    nativeSameFOriginalLeftReducedClosedFibreTriple_fst f a b c ≫
      nativeSameFOriginalReducedCechPairToGlued f a b =
        nativeSameFOriginalReducedCechTripleToGlued f a b c :=
  (Category.assoc _ _ _).symm

private theorem nativeSameFOriginalReducedCechFace_ac_overGlued :
    nativeSameFOriginalLeftReducedClosedFibreTriple_snd f a b c ≫
      nativeSameFOriginalReducedCechPairToGlued f a c =
        nativeSameFOriginalReducedCechTripleToGlued f a b c := by
  let l₁ := nativeSameFOriginalLeftReducedClosedFibrePair_left f a b
  let l₂ := nativeSameFOriginalLeftReducedClosedFibrePair_left f a c
  let x := nativeSameFOriginalLeftReducedClosedFibreTriple_fst f a b c
  let y := nativeSameFOriginalLeftReducedClosedFibreTriple_snd f a b c
  let j := nativeSameFOriginalReducedClosedFibreGluedChartIncl f a
  letI : IsOpenImmersion l₁ := nativeSameFOriginalLeftReducedClosedFibrePair_left_open f a b
  letI : IsOpenImmersion l₂ := nativeSameFOriginalLeftReducedClosedFibrePair_left_open f a c
  have e : x ≫ l₁ = y ≫ l₂ := pullback.condition
  exact (Category.assoc y l₂ j).symm.trans (congrArg (fun m => m ≫ j) e.symm)

abbrev nativeSameFOriginalReducedCechFace_bc :
    nativeSameFOriginalLeftReducedClosedFibreTriple f a b c ⟶
      nativeSameFOriginalLeftReducedClosedFibrePair f b c :=
  nativeSameFOriginalLeftReducedClosedFibreTriple_rotate f a b c ≫
    nativeSameFOriginalLeftReducedClosedFibreTriple_fst f b c a

private theorem nativeSameFOriginalReducedCechFace_bc_overGlued :
    nativeSameFOriginalReducedCechFace_bc f a b c ≫
      nativeSameFOriginalReducedCechPairToGlued f b c =
        nativeSameFOriginalReducedCechTripleToGlued f a b c := by
  let t := nativeSameFOriginalLeftReducedClosedFibreTriple_rotate f a b c
  let p := nativeSameFOriginalLeftReducedClosedFibreTriple_fst f b c a
  let l := nativeSameFOriginalLeftReducedClosedFibrePair_left f b c
  let j := nativeSameFOriginalReducedClosedFibreGluedChartIncl f b
  change (t ≫ p) ≫ (l ≫ j) = _
  calc
    _ = t ≫ ((p ≫ l) ≫ j) := by simp only [Category.assoc]
    _ = _ := nativeSameFOriginalLeftReducedClosedFibreTriple_rotate_overGlued_fst f a b c

theorem nativeSameFOriginalReducedCechFace_ab_le :
    nativeSameFOriginalReducedCechTripleImage f a b c ≤ nativeSameFOriginalReducedCechPairImage f a b :=
  nativeSameFCechImage_le_of_face rfl rfl
    (nativeSameFOriginalLeftReducedClosedFibreTriple_fst f a b c)
    (nativeSameFOriginalReducedCechFace_ab_overGlued f a b c)

theorem nativeSameFOriginalReducedCechFace_ac_le :
    nativeSameFOriginalReducedCechTripleImage f a b c ≤ nativeSameFOriginalReducedCechPairImage f a c :=
  nativeSameFCechImage_le_of_face rfl rfl
    (nativeSameFOriginalLeftReducedClosedFibreTriple_snd f a b c)
    (nativeSameFOriginalReducedCechFace_ac_overGlued f a b c)

theorem nativeSameFOriginalReducedCechFace_bc_le :
    nativeSameFOriginalReducedCechTripleImage f a b c ≤ nativeSameFOriginalReducedCechPairImage f b c :=
  nativeSameFCechImage_le_of_face rfl rfl
    (nativeSameFOriginalReducedCechFace_bc f a b c)
    (nativeSameFOriginalReducedCechFace_bc_overGlued f a b c)

theorem nativeSameFOriginalReducedCechFace_ab_image_square :
    nativeSameFOriginalLeftReducedClosedFibreTriple_fst f a b c ≫
        (nativeSameFOriginalReducedCechPairImageIso f a b).hom =
      (nativeSameFOriginalReducedCechTripleImageIso f a b c).hom ≫
        (nativeSameFOriginalReducedClosedFibreGlued f).homOfLE
          (nativeSameFOriginalReducedCechFace_ab_le f a b c) :=
  nativeSameFCechImage_face_square _ _
    (nativeSameFOriginalReducedCechTripleImageIso_ι f a b c)
    (nativeSameFOriginalReducedCechPairImageIso_ι f a b) _
    (nativeSameFOriginalReducedCechFace_ab_overGlued f a b c) _

theorem nativeSameFOriginalReducedCechFace_ac_image_square :
    nativeSameFOriginalLeftReducedClosedFibreTriple_snd f a b c ≫
        (nativeSameFOriginalReducedCechPairImageIso f a c).hom =
      (nativeSameFOriginalReducedCechTripleImageIso f a b c).hom ≫
        (nativeSameFOriginalReducedClosedFibreGlued f).homOfLE
          (nativeSameFOriginalReducedCechFace_ac_le f a b c) :=
  nativeSameFCechImage_face_square _ _
    (nativeSameFOriginalReducedCechTripleImageIso_ι f a b c)
    (nativeSameFOriginalReducedCechPairImageIso_ι f a c) _
    (nativeSameFOriginalReducedCechFace_ac_overGlued f a b c) _

theorem nativeSameFOriginalReducedCechFace_bc_image_square :
    nativeSameFOriginalReducedCechFace_bc f a b c ≫
        (nativeSameFOriginalReducedCechPairImageIso f b c).hom =
      (nativeSameFOriginalReducedCechTripleImageIso f a b c).hom ≫
        (nativeSameFOriginalReducedClosedFibreGlued f).homOfLE
          (nativeSameFOriginalReducedCechFace_bc_le f a b c) :=
  nativeSameFCechImage_face_square _ _
    (nativeSameFOriginalReducedCechTripleImageIso_ι f a b c)
    (nativeSameFOriginalReducedCechPairImageIso_ι f b c) _
    (nativeSameFOriginalReducedCechFace_bc_overGlued f a b c) _

#print axioms nativeSameFOriginalReducedCechFace_ab_image_square
#print axioms nativeSameFOriginalReducedCechFace_ac_image_square
#print axioms nativeSameFOriginalReducedCechFace_bc_image_square
end HigherReconstruction.D5ActualAffine
end
