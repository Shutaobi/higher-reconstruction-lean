import HigherReconstruction.DiagonalBRTVActualSYLiteralCokerTypedSquares31

/-! Pull genuine categorical functor laws back through a faithful
comparison. The lift takes the already specified objects and
arrows; it does not use an inverse equivalence or replace the
original target. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory
universe u v w a b c

/-- Change only the last arrow of an actual commuting square by an
ordinary equality in its fixed Hom. -/
theorem epActualArrowSquare_right_eq31 {D : Type w} [Category.{c} D]
    {A B A' B' : D} {f : A ⟶ B} {l : A ⟶ A'} {r : B ⟶ B'} {g g' : A' ⟶ B'}
    (h : actualArrowSquare31 f l r g) (e : g=g') :
    actualArrowSquare31 f l r g' := e ▸ h

section Faithful
variable {C : Type u} {D : Type v} {T : Type w}
  [Category.{a} C] [Category.{b} D] [Category.{c} T]
variable (H : D ⥤ T) [H.Faithful] (K : C ⥤ T)
variable (obj : C → D) (read : ∀ {A B : C}, (A ⟶ B) → (obj A ⟶ obj B))
variable (iso : ∀ A, H.obj (obj A) ≅ K.obj A)
variable (square : ∀ {A B : C} (f : A ⟶ B),
  actualArrowSquare31 (H.map (read f)) (iso A).hom (iso B).hom (K.map f))

def epFaithfulArrowLift31 : C ⥤ D where
  obj := obj
  map := read
  map_id A := by
    apply H.map_injective
    apply (cancel_mono (iso A).hom).mp
    change H.map (read (𝟙 A)) ≫ (iso A).hom = H.map (𝟙 (obj A)) ≫ (iso A).hom
    have h : H.map (read (𝟙 A)) ≫ (iso A).hom = (iso A).hom ≫ K.map (𝟙 A) := square (𝟙 A)
    rw [h,K.map_id,H.map_id,Category.comp_id,Category.id_comp]
  map_comp {A B D'} f g := by
    apply H.map_injective
    apply (cancel_mono (iso D').hom).mp
    change H.map (read (f≫g)) ≫ (iso D').hom =
      H.map (read f ≫ read g) ≫ (iso D').hom
    have h : H.map (read (f≫g)) ≫ (iso D').hom = (iso A).hom ≫ K.map (f≫g) := square (f≫g)
    have hf : H.map (read f) ≫ (iso B).hom = (iso A).hom ≫ K.map f := square f
    have hg : H.map (read g) ≫ (iso D').hom = (iso B).hom ≫ K.map g := square g
    calc
      _ = (iso A).hom ≫ K.map (f≫g) := h
      _ = (iso A).hom ≫ (K.map f ≫ K.map g) := by rw [K.map_comp]
      _ = ((iso A).hom ≫ K.map f) ≫ K.map g := (Category.assoc _ _ _).symm
      _ = (H.map (read f) ≫ (iso B).hom) ≫ K.map g := congrArg (fun t => t ≫ K.map g) hf.symm
      _ = H.map (read f) ≫ ((iso B).hom ≫ K.map g) := Category.assoc _ _ _
      _ = H.map (read f) ≫ (H.map (read g) ≫ (iso D').hom) :=
        congrArg (fun t => H.map (read f) ≫ t) hg.symm
      _ = _ := by rw [H.map_comp,Category.assoc]

def epFaithfulArrowLift_iso31 :
    epFaithfulArrowLift31 H K obj read iso square ⋙ H ≅ K :=
  NatIso.ofComponents iso (fun {_A _B} f => square f)

theorem epFaithfulArrowLift_readSame31 {A B : C} (f : A ⟶ B) (g : obj A ⟶ obj B)
    (h : actualArrowSquare31 (H.map g) (iso A).hom (iso B).hom (K.map f)) :
    (epFaithfulArrowLift31 H K obj read iso square).map f = g :=
  H.map_injective ((cancel_mono (iso B).hom).mp
    ((show H.map (read f) ≫ (iso B).hom = (iso A).hom ≫ K.map f from square f).trans (show H.map g ≫ (iso B).hom = (iso A).hom ≫ K.map f from h).symm))

end Faithful

#print axioms epFaithfulArrowLift31
#print axioms epFaithfulArrowLift_iso31
#print axioms epFaithfulArrowLift_readSame31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
