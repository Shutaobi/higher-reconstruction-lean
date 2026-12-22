import HigherReconstruction.DiagonalBRTVStrictClosedLiftHZeroMapValue31

/-! Exact H⁰ functors stored at a fixed object map and fixed graded
Hom carriers. Equality of map values on this shared carrier proves
strict equality of the associated ordinary functors. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open CategoryTheory
universe u v w a b
variable {k : Type u} [Field k] {S : Type w}
variable {C : Type a} [_root_.CategoryTheory.Category C]
variable (L : Table.{u,v,w} k S) (o : C → S)

structure BoxedHZeroMaps31 where
  map {A B : C} (f : A ⟶ B) : L.Hom (o A) (o B) 0
  one (A : C) : map (𝟙 A) = L.ident (o A)
  mul {A B D : C} (f : A ⟶ B) (g : B ⟶ D) :
    map (f ≫ g) = L.comp (zero_add (0:ℤ)) (map g) (map f)

def BoxedHZeroMaps31.toFunctor {L : Table.{u,v,w} k S} {o : C → S}
    (G : BoxedHZeroMaps31 L o) : C ⥤ Table.OriginalHZeroObj31 L where
  obj A := ⟨o A⟩
  map := G.map
  map_id := G.one
  map_comp := G.mul

theorem BoxedHZeroMaps31.toFunctor_congr {L : Table.{u,v,w} k S} {o : C → S}
    (P J : BoxedHZeroMaps31 L o)
    (h : ∀ {A B : C} (f : A ⟶ B), P.map f = J.map f) :
    P.toFunctor = J.toFunctor := by
  cases P with
  | mk p p0 p1 =>
    cases J with
    | mk j j0 j1 =>
      have e : @p = @j := funext fun A => funext fun B => funext fun f => h f
      subst j
      rfl

variable {L} {M : Table.{u,v+1,w} k S}
variable (J : Table.StrictConeFunctor31 (liftTable L) M (fun X : S => X))
variable (r : ∀ {X Y : C}, (X ⟶ Y) → L.ZMap (o X) (o Y) 0)
variable (h0 : ∀ X : C, r (𝟙 X) = ⟨L.id (o X),L.closed (o X)⟩)
variable (h1 : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
  r (f ≫ g) = L.zcomp (zero_add (0:ℤ)) (r g) (r f))
variable {D : Type b} [_root_.CategoryTheory.Category D] (K : D ⥤ C)

def strictClosedLiftHZeroPrecompBox31 : BoxedHZeroMaps31 M (fun X => o (K.obj X)) where
  map f := strictClosedLiftHZeroMapValue31 J o r (K.map f)
  one A := (K ⋙ strictClosedLiftHZeroDirect31 J o r h0 h1).map_id A
  mul f g := (K ⋙ strictClosedLiftHZeroDirect31 J o r h0 h1).map_comp f g

#check @strictClosedLiftHZeroPrecompBox31
theorem strictClosedLiftHZeroPrecompBox_eq31 :
    (strictClosedLiftHZeroPrecompBox31 (J:=J) (o:=o) (r:=r) (h0:=h0) (h1:=h1) (K:=K)).toFunctor =
      K ⋙ strictClosedLiftHZeroDirect31 J o r h0 h1 := rfl

#print axioms BoxedHZeroMaps31.toFunctor_congr
#print axioms strictClosedLiftHZeroPrecompBox_eq31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
