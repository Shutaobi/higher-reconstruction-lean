import HigherReconstruction.DiagonalBRTVStrictMarkedConePush31
import HigherReconstruction.DiagonalBRTVCohsStrictDgReadback31
import Mathlib.CategoryTheory.Whiskering

/-! Strict dg composition induces the same ordinary H⁰ composition
when the actual linear maps agree in every degree. This keeps the
original source and does not assume a Hom quasi-isomorphism. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open CategoryTheory
open DiagonalClasses (cls exacts onH onH_cls)
universe u v w t
variable {k : Type u} [Field k] {X : Type w} {Y : Type t}
variable {L Q : Table.{u,v,w} k X} {M : Table.{u,v,t} k Y} {F : X → Y}

def StrictConeFunctor31.toCohsDgReadback31 (G : StrictConeFunctor31 L M F) :
    CohsStrictDgReadback31 L M where
  toClosedHZeroReadback31 :=
    ⟨F,G.map,G.unit,fun {_ _ _} f g => G.comp (zero_add (0:ℤ)) f.val g.val⟩
  mul {A B C p q n} e f g := G.comp (a:=A) (b:=B) (c:=C) (i:=p) (j:=q) (n:=n) e f g

def strictConeFunctorHZeroCompIso31 (G : StrictConeFunctor31 L Q (fun A : X => A))
    (H : StrictConeFunctor31 Q M F) (K : StrictConeFunctor31 L M F)
    (h : ∀ A B n x, (H.map A B).app n ((G.map A B).app n x) = (K.map A B).app n x) :
    closedHZeroReadbackFunctor31 G.toCohsDgReadback31.toClosedHZeroReadback31 ⋙
      closedHZeroReadbackFunctor31 H.toCohsDgReadback31.toClosedHZeroReadback31 ≅
      closedHZeroReadbackFunctor31 K.toCohsDgReadback31.toClosedHZeroReadback31 :=
  NatIso.ofComponents (fun A => Iso.refl (⟨F A.val⟩ : OriginalHZeroObj31 M)) (by
    intro A B f
    let J : OriginalHZeroObj31 L ⥤ OriginalHZeroObj31 M :=
      closedHZeroReadbackFunctor31 G.toCohsDgReadback31.toClosedHZeroReadback31 ⋙
        closedHZeroReadbackFunctor31 H.toCohsDgReadback31.toClosedHZeroReadback31
    let P : OriginalHZeroObj31 L ⥤ OriginalHZeroObj31 M :=
      closedHZeroReadbackFunctor31 K.toCohsDgReadback31.toClosedHZeroReadback31
    have hm : J.map f = P.map f := by
      obtain ⟨x,rfl⟩ := (exacts (L.hom A.val B.val) 0).mkQ_surjective f
      change onH (H.map A.val B.val) 0 (onH (G.map A.val B.val) 0 (cls (L.hom A.val B.val) 0 x)) =
        onH (K.map A.val B.val) 0 (cls (L.hom A.val B.val) 0 x)
      simp only [onH_cls]
      exact congrArg (cls (M.hom (F A.val) (F B.val)) 0) (Subtype.ext (h A.val B.val 0 x.val))
    have hr : J.map f ≫ 𝟙 (J.obj B) = J.map f := CategoryTheory.Category.comp_id _
    have hl : 𝟙 (P.obj A) ≫ P.map f = P.map f := CategoryTheory.Category.id_comp _
    exact hr.trans (hm.trans hl.symm))

#print axioms StrictConeFunctor31.toCohsDgReadback31
#print axioms strictConeFunctorHZeroCompIso31
end HigherReconstruction.PointRecovery.Morita.Table
end
