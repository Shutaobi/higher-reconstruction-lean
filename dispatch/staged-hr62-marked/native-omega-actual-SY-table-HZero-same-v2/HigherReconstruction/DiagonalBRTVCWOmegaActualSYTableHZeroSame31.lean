import HigherReconstruction.DiagonalBRTVCWOmegaActualSYTable31
import HigherReconstruction.DiagonalBRTVCWOmegaActualHZeroCategory31
import HigherReconstruction.DiagonalBRTVOriginalTableHZeroCategory31

/-! The Table-generated H⁰ category of the literal SY dg table
agrees strictly with the actual native H⁰ cup category. This is an
identity-on-Hom comparison proved on actual closed representatives. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory
open BoundedSingularHom (cochain)
open DiagonalClasses (H cls exacts)
open PointRecovery.Morita.Table (OriginalHZeroObj31)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

theorem actualSYTableHZero_comp31 (a : H (cochain k A B) 0) (b : H (cochain k B C) 0) :
    (actualSYTable31 k (R:=R)).comp (zero_add (0 : ℤ)) b a =
      boundedCupHZero31 k a b := by
  obtain ⟨a₀,rfl⟩ := (exacts (cochain k A B) 0).mkQ_surjective a
  obtain ⟨b₀,rfl⟩ := (exacts (cochain k B C) 0).mkQ_surjective b
  have h := PointRecovery.Morita.Table.comp_cls (actualSYTable31 k (R:=R))
    (U:=A) (V:=B) (W:=C) (zero_add (0 : ℤ)) b₀ a₀
  rw [boundedCupHZero_cls31]
  refine h.trans ?_
  apply congrArg (cls (cochain k A C) 0)
  apply Subtype.ext
  exact actualSYTableM31_apply k (A:=A) (B:=B) (C:=C) (p:=0) (q:=0)
    (zero_add (0 : ℤ)) b₀.val a₀.val

def actualSYHZeroToTable31 :
    ActualSYHZeroObj31 k R ⥤ OriginalHZeroObj31 (actualSYTable31 k (R:=R)) where
  obj A := ⟨A.native⟩
  map f := f
  map_id _ := rfl
  map_comp f g := (actualSYTableHZero_comp31 k f g).symm

def actualSYHZeroFromTable31 :
    OriginalHZeroObj31 (actualSYTable31 k (R:=R)) ⥤ ActualSYHZeroObj31 k R where
  obj A := ⟨A.val⟩
  map f := f
  map_id _ := rfl
  map_comp f g := actualSYTableHZero_comp31 k f g

theorem actualSYHZeroToFromTable31 :
    actualSYHZeroToTable31 k (R:=R) ⋙ actualSYHZeroFromTable31 k (R:=R) = 𝟭 _ := rfl

theorem actualSYHZeroFromToTable31 :
    actualSYHZeroFromTable31 k (R:=R) ⋙ actualSYHZeroToTable31 k (R:=R) = 𝟭 _ := rfl

#print axioms actualSYTableHZero_comp31
#print axioms actualSYHZeroToFromTable31
#print axioms actualSYHZeroFromToTable31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
