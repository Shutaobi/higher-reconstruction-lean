import HigherReconstruction.DiagonalBRTVStrictConeFunctorHZeroComp31

/-! Coefficientwise equality on the same actual singleton labels
induces the ordinary H⁰ square. The direct ingress on the right
has the identity object map, exactly as in the two native quotients. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open CategoryTheory
open DiagonalClasses (cls exacts onH onH_cls)
universe u v w t z
variable {k : Type u} [Field k]
variable {S : Type w} {T : Type t} {U : Type z}
variable {L Q : Table.{u,v,w} k S} {P : Table.{u,v,t} k T}
variable {M : Table.{u,v,z} k U}
variable {a : S → T} {b : T → U}

def strictSingletonHZeroSquare31
    (I : StrictConeFunctor31 L P a) (K : StrictConeFunctor31 P M b)
    (J : StrictConeFunctor31 L Q (fun A : S => A))
    (N : StrictConeFunctor31 Q M (fun A => b (a A)))
    (r : ∀ A B n (x : (L.hom A B).X n),
      (K.map (a A) (a B)).app n ((I.map A B).app n x) =
        (N.map A B).app n ((J.map A B).app n x)) :
    closedHZeroReadbackFunctor31 I.toCohsDgReadback31.toClosedHZeroReadback31 ⋙
        closedHZeroReadbackFunctor31 K.toCohsDgReadback31.toClosedHZeroReadback31 ≅
      closedHZeroReadbackFunctor31 J.toCohsDgReadback31.toClosedHZeroReadback31 ⋙
        closedHZeroReadbackFunctor31 N.toCohsDgReadback31.toClosedHZeroReadback31 :=
  NatIso.ofComponents (fun A => Iso.refl (⟨b (a A.val)⟩ : OriginalHZeroObj31 M)) (by
    intro A B f
    let KA : OriginalHZeroObj31 L ⥤ OriginalHZeroObj31 M :=
      closedHZeroReadbackFunctor31 I.toCohsDgReadback31.toClosedHZeroReadback31 ⋙
        closedHZeroReadbackFunctor31 K.toCohsDgReadback31.toClosedHZeroReadback31
    let KB : OriginalHZeroObj31 L ⥤ OriginalHZeroObj31 M :=
      closedHZeroReadbackFunctor31 J.toCohsDgReadback31.toClosedHZeroReadback31 ⋙
        closedHZeroReadbackFunctor31 N.toCohsDgReadback31.toClosedHZeroReadback31
    have hf : KA.map f = KB.map f := by
      obtain ⟨x,rfl⟩ := (exacts (L.hom A.val B.val) 0).mkQ_surjective f
      change onH (K.map (a A.val) (a B.val)) 0
          (onH (I.map A.val B.val) 0 (cls (L.hom A.val B.val) 0 x)) =
        onH (N.map A.val B.val) 0
          (onH (J.map A.val B.val) 0 (cls (L.hom A.val B.val) 0 x))
      simp only [onH_cls]
      exact congrArg (cls (M.hom (b (a A.val)) (b (a B.val))) 0)
        (Subtype.ext (r A.val B.val 0 x.val))
    have hr : KA.map f ≫ 𝟙 (KA.obj B) = KA.map f := CategoryTheory.Category.comp_id _
    have hl : 𝟙 (KB.obj A) ≫ KB.map f = KB.map f := CategoryTheory.Category.id_comp _
    exact hr.trans (hf.trans hl.symm))

#print axioms strictSingletonHZeroSquare31
end HigherReconstruction.PointRecovery.Morita.Table
end
