import HigherReconstruction.DiagonalBRTVActualKoszulHomotopyQuotient31
import Mathlib.CategoryTheory.Localization.Predicate

/-! Localizing the actual strict finite K homotopy quotient at the
image of the genuine all-degree quasi-isomorphisms gives exactly
the existing native first derived category. Both factorization
functors preserve the same displayed raw arrows. This does not yet
construct a finite roof calculus or an R–K comparison equivalence. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian CategoryTheory
universe u
variable {k I : Type u} [Field k] (F : P k I)

def nativeKoszulHomotopyQuasi31 : MorphismProperty (NativeKoszulHomotopyCat31 F) :=
  (quasi31 F).map (nativeKoszulHomotopyProjection31 F)

abbrev NativeKoszulHomotopyDerived31 := (nativeKoszulHomotopyQuasi31 F).Localization
abbrev nativeKoszulHomotopyQ31 : NativeKoszulHomotopyCat31 F ⥤ NativeKoszulHomotopyDerived31 F :=
  (nativeKoszulHomotopyQuasi31 F).Q

theorem nativeKoszulHomotopyRaw_inverts31 :
    (quasi31 F).IsInvertedBy (nativeKoszulHomotopyProjection31 F ⋙ nativeKoszulHomotopyQ31 F) := by
  intro A B f hf
  exact (nativeKoszulHomotopyQuasi31 F).Q_inverts ((nativeKoszulHomotopyProjection31 F).map f)
    ((quasi31 F).map_mem_map (nativeKoszulHomotopyProjection31 F) f hf)

theorem nativeKoszulHomotopyDerived_inverts31 :
    (nativeKoszulHomotopyQuasi31 F).IsInvertedBy (nativeKoszulHomotopyToDerived31 F) := by
  apply (MorphismProperty.IsInvertedBy.map_iff (quasi31 F)
    (nativeKoszulHomotopyProjection31 F) (nativeKoszulHomotopyToDerived31 F)).2
  rw [nativeKoszulHomotopyToDerived_fac31]
  exact q31_inverts (F:=F)

def nativeKoszulDerivedToHomotopyDerived31 : derived31 F ⥤ NativeKoszulHomotopyDerived31 F :=
  Localization.Construction.lift _
    (nativeKoszulHomotopyRaw_inverts31 F)

def nativeKoszulHomotopyDerivedToDerived31 : NativeKoszulHomotopyDerived31 F ⥤ derived31 F :=
  Localization.Construction.lift _
    (nativeKoszulHomotopyDerived_inverts31 F)

theorem nativeKoszulDerivedToHomotopyDerived_fac31 :
    q31 F ⋙ nativeKoszulDerivedToHomotopyDerived31 F =
      nativeKoszulHomotopyProjection31 F ⋙ nativeKoszulHomotopyQ31 F :=
  Localization.Construction.fac _ _

theorem nativeKoszulHomotopyDerivedToDerived_fac31 :
    nativeKoszulHomotopyQ31 F ⋙ nativeKoszulHomotopyDerivedToDerived31 F =
      nativeKoszulHomotopyToDerived31 F :=
  Localization.Construction.fac _ _

def nativeKoszulHomotopyDerivedEquiv31 : derived31 F ≌ NativeKoszulHomotopyDerived31 F := by
  let X := nativeKoszulDerivedToHomotopyDerived31 F
  let Y := nativeKoszulHomotopyDerivedToDerived31 F
  let p := nativeKoszulHomotopyProjection31 F
  let q := nativeKoszulHomotopyQ31 F
  let H := nativeKoszulHomotopyToDerived31 F
  have hx : q31 F ⋙ X = p ⋙ q := nativeKoszulDerivedToHomotopyDerived_fac31 F
  have hy : q ⋙ Y = H := nativeKoszulHomotopyDerivedToDerived_fac31 F
  have hz : p ⋙ H = q31 F := nativeKoszulHomotopyToDerived_fac31 F
  refine CategoryTheory.Equivalence.mk X Y (eqToIso ?_) (eqToIso ?_)
  · apply Localization.Construction.uniq (W:=quasi31 F)
    calc
      _ = q31 F := rfl
      _ = p ⋙ H := hz.symm
      _ = p ⋙ (q ⋙ Y) := congrArg (fun T => p ⋙ T) hy.symm
      _ = (p ⋙ q) ⋙ Y := (Functor.assoc _ _ _).symm
      _ = (q31 F ⋙ X) ⋙ Y := congrArg (fun T => T ⋙ Y) hx.symm
      _ = _ := Functor.assoc _ _ _
  · apply Localization.Construction.uniq (W:=nativeKoszulHomotopyQuasi31 F)
    apply CategoryTheory.Quotient.lift_unique' (nativeKoszulHomotopyRel31 F)
    calc
      _ = p ⋙ ((q ⋙ Y) ⋙ X) := congrArg (fun T => p ⋙ T) (Functor.assoc _ _ _).symm
      _ = p ⋙ (H ⋙ X) := congrArg (fun T => p ⋙ (T ⋙ X)) hy
      _ = (p ⋙ H) ⋙ X := (Functor.assoc _ _ _).symm
      _ = q31 F ⋙ X := congrArg (fun T => T ⋙ X) hz
      _ = p ⋙ q := hx
      _ = _ := rfl

#print axioms nativeKoszulHomotopyRaw_inverts31
#print axioms nativeKoszulHomotopyDerived_inverts31
#print axioms nativeKoszulDerivedToHomotopyDerived_fac31
#print axioms nativeKoszulHomotopyDerivedToDerived_fac31
#print axioms nativeKoszulHomotopyDerivedEquiv31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
