import HigherReconstruction.DiagonalBRTVNativeSingletonRightConeMatch31
import HigherReconstruction.DiagonalBRTVMarkedConeClass31
import HigherReconstruction.DiagonalBRTVOriginalTableHZeroCategory31
import Mathlib.CategoryTheory.MorphismProperty.Basic
import Mathlib.CategoryTheory.Functor.FullyFaithful

/-! Calibrate a literal pretr cone on the same native singleton arrow.
The only model-side inputs identify the ordinary realization with
the literal one-cell and two-cell right modules. The homotopy
equivalence to the represented native Test object is proved. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open CategoryTheory DiagonalRight NativeSizedDGRight31
universe u h
variable {k : Type u} [Field k] {S : Type (u+1)}
variable {L : Table.{u,u+1,u+1} k S}
variable {CH : Type h} [CategoryTheory.Category CH]
variable (i : OriginalHZeroObj31 L ⥤ CH) (cone : CategoryTheory.Arrow CH → CH)

abbrev NativeRightHZero31 (L : Table.{u,u+1,u+1} k S) :=
  OriginalHZeroObj31 (sizedRightAllTable31 (singletonRightSource31 L))

variable (rho : CH ⥤ NativeRightHZero31 L)

def LiteralHullRightSingletonRead31 : Prop :=
  ∀ A : S, Nonempty (rho.obj (i.obj ⟨A⟩) ≅
    (⟨singletonRightRep31 L A⟩ : NativeRightHZero31 L))

def LiteralHullRightConeRead31 : Prop :=
  ∀ {A B : S} (f : L.ZMap A B 0),
    Nonempty (rho.obj (cone (CategoryTheory.Arrow.mk
      (i.map (show (⟨A⟩ : OriginalHZeroObj31 L) ⟶ ⟨B⟩ from degreeZero f)))) ≅
      (⟨singletonRightCone31 f⟩ : NativeRightHZero31 L))

theorem nativeRightHullConeDisplay31 [rho.Full] [rho.Faithful]
    (hSingleton : LiteralHullRightSingletonRead31 i rho)
    (hCone : LiteralHullRightConeRead31 i cone rho)
    {A B Z : S} (f : L.Hom A B 0) (h : L.ConeOverClass31 f Z) :
    Nonempty (i.obj ⟨Z⟩ ≅ cone (CategoryTheory.Arrow.mk
      (i.map (show (⟨A⟩ : OriginalHZeroObj31 L) ⟶ ⟨B⟩ from f)))) := by
  obtain ⟨c,hf,hc⟩ := h
  subst f
  obtain ⟨e⟩ := hSingleton Z
  obtain ⟨a⟩ := hCone c.f
  obtain ⟨m,_⟩ := c.singletonRightCone_match31 hc
  let m' := originalHZeroMatchIso31 (sizedRightAllTable31 (singletonRightSource31 L)) m
  exact ⟨rho.preimageIso (e.trans (m'.symm.trans a.symm))⟩

#print axioms LiteralHullRightSingletonRead31
#print axioms LiteralHullRightConeRead31
#print axioms nativeRightHullConeDisplay31
end HigherReconstruction.PointRecovery.Morita.Table
end
