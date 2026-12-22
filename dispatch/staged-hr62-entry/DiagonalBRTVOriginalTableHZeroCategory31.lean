import HigherReconstruction.DiagonalBRTVIdentity
import Mathlib.CategoryTheory.Iso

/-! The ordinary category of the original table's degree-zero
cohomology. Objects, composition, and identities are exactly the
existing chosen model's ones. The wrapper only installs the genuine
category structure and knows nothing about a source comparison. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open CategoryTheory
universe u v w
variable {k : Type u} [Field k] {S : Type w} (L : Table.{u,v,w} k S)

structure OriginalHZeroObj31 (L : Table.{u,v,w} k S) where
  val : S

instance originalHZeroCategory31 : CategoryTheory.Category.{v} (OriginalHZeroObj31 L) where
  Hom A B := L.Hom A.val B.val 0
  id A := L.ident A.val
  comp f g := L.comp (zero_add (0:ℤ)) g f
  id_comp f := (unitH f).2
  comp_id f := (unitH f).1
  assoc f g h := (Karoubi.assoc h g f).symm

def originalHZeroMatchIso31 {A B : S} (a : L.Match A B) :
    (⟨A⟩ : OriginalHZeroObj31 L) ≅ ⟨B⟩ where
  hom := degreeZero a.f
  inv := degreeZero a.g
  hom_inv_id := a.gf
  inv_hom_id := a.fg

theorem originalHZeroMatchIso31_hom {A B : S} (a : L.Match A B) :
    (originalHZeroMatchIso31 L a).hom = degreeZero a.f := rfl

theorem originalHZeroMatchIso31_inv {A B : S} (a : L.Match A B) :
    (originalHZeroMatchIso31 L a).inv = degreeZero a.g := rfl

theorem originalHZero_isIso_iff31 {A B : S} (f : L.Hom A B 0) :
    IsIso (show (⟨A⟩ : OriginalHZeroObj31 L) ⟶ (⟨B⟩ : OriginalHZeroObj31 L) from f) ↔
      L.Invertible f := by
  constructor
  · intro h
    let f' : (⟨A⟩ : OriginalHZeroObj31 L) ⟶ (⟨B⟩ : OriginalHZeroObj31 L) := f
    letI : IsIso f' := h
    exact ⟨inv f',IsIso.hom_inv_id f',IsIso.inv_hom_id f'⟩
  · rintro ⟨g,hg,hk⟩
    exact ⟨⟨(show (⟨B⟩ : OriginalHZeroObj31 L) ⟶ (⟨A⟩ : OriginalHZeroObj31 L) from g),hg,hk⟩⟩

#print axioms originalHZeroCategory31
#print axioms originalHZeroMatchIso31
#print axioms originalHZero_isIso_iff31
end HigherReconstruction.PointRecovery.Morita.Table
end
