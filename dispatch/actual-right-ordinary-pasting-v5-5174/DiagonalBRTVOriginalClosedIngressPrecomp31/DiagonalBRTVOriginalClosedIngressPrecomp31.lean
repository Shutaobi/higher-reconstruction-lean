import HigherReconstruction.DiagonalBRTVOriginalTableClosedZeroCategoryGlue31

/-! Precompose the actual one-layer original closed ingress, with
fixed label and closed-arrow data. This prevents large-model
functor composition from being normalized at its use site. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open CategoryTheory
universe u v w a b
variable {k : Type u} [Field k] {S : Type w}
variable {A : Type a} {B : Type b} [_root_.CategoryTheory.Category A] [_root_.CategoryTheory.Category B]
variable (L : Table.{u,v,w} k S) (K : A ⥤ B) (o : B → S)
variable (r : ∀ {X Y : B}, (X ⟶ Y) → L.ZMap (o X) (o Y) 0)
variable (h0 : ∀ X : B, r (𝟙 X) = ⟨L.id (o X),L.closed (o X)⟩)
variable (h1 : ∀ {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z),
  r (f ≫ g) = L.zcomp (zero_add (0:ℤ)) (r g) (r f))

def originalClosedIngressPrecomp31 : A ⥤ OriginalHZeroObj31 L :=
  L.originalFunctor_of_strictClosedZero31 (fun X => o (K.obj X))
    (fun {_ _} f => r (K.map f))
    (fun X => (congrArg (fun t : K.obj X ⟶ K.obj X => r t) (K.map_id X)).trans (h0 (K.obj X)))
    (fun {X _Y Z} f g =>
      (congrArg (fun t : K.obj X ⟶ K.obj Z => r t) (K.map_comp f g)).trans (h1 (K.map f) (K.map g)))

theorem originalClosedIngressPrecomp_eq31 :
    originalClosedIngressPrecomp31 L K o r h0 h1 =
      K ⋙ L.originalFunctor_of_strictClosedZero31 o r h0 h1 := rfl

#print axioms originalClosedIngressPrecomp31
#print axioms originalClosedIngressPrecomp_eq31
end HigherReconstruction.PointRecovery.Morita.Table
end
