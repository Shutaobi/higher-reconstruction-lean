import HigherReconstruction.DiagonalBRTVStrictConeFunctorHZeroComp31
import HigherReconstruction.DiagonalBRTVTableHomLiftStrictCone31
import HigherReconstruction.DiagonalBRTVTableHomLiftHZero31

/-! Ordinary H⁰ maps for the real Hom-universe lift commute with
strict dg functors on every original class. The round trip on H⁰
keeps the exact labels, products and morphisms. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open CategoryTheory
open DiagonalClasses (cls exacts onH onH_cls)
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T} {G : S → T}

abbrev strictConeFunctorHZero31 (f : Table.StrictConeFunctor31 L M G) :=
  Table.closedHZeroReadbackFunctor31 f.toCohsDgReadback31.toClosedHZeroReadback31

theorem strictConeHomLiftHZero_map31 (f : Table.StrictConeFunctor31 L M G)
    {A B : Table.OriginalHZeroObj31 L} (m : A ⟶ B) :
    (liftTableHZeroUp31 L ⋙ strictConeFunctorHZero31 (strictConeHomLift31 f)).map m =
      (strictConeFunctorHZero31 f ⋙ liftTableHZeroUp31 M).map m := by
  obtain ⟨x,rfl⟩ := (exacts (L.hom A.val B.val) 0).mkQ_surjective m
  change onH ((strictConeHomLift31 f).map A.val B.val) 0
      (liftHZeroEquiv31 L A.val B.val (cls (L.hom A.val B.val) 0 x)) =
        liftHZeroEquiv31 M (G A.val) (G B.val) (onH (f.map A.val B.val) 0 (cls (L.hom A.val B.val) 0 x))
  rw [liftHZeroEquiv31_cls,onH_cls,onH_cls,liftHZeroEquiv31_cls]
  exact congrArg (cls ((liftTable M).hom (G A.val) (G B.val)) 0)
    (Subtype.ext (strictConeHomLift_app31 f A.val B.val 0 x.val))

def strictConeHomLiftHZeroIso31 (f : Table.StrictConeFunctor31 L M G) :
    liftTableHZeroUp31 L ⋙ strictConeFunctorHZero31 (strictConeHomLift31 f) ≅
      strictConeFunctorHZero31 f ⋙ liftTableHZeroUp31 M :=
  NatIso.ofComponents (fun A => Iso.refl (⟨G A.val⟩ : Table.OriginalHZeroObj31 (liftTable M))) (by
    intro A B x
    let J := liftTableHZeroUp31 L ⋙ strictConeFunctorHZero31 (strictConeHomLift31 f)
    let P := strictConeFunctorHZero31 f ⋙ liftTableHZeroUp31 M
    have hr : J.map x ≫ 𝟙 (J.obj B) = J.map x := CategoryTheory.Category.comp_id _
    have hl : 𝟙 (P.obj A) ≫ P.map x = P.map x := CategoryTheory.Category.id_comp _
    exact hr.trans ((strictConeHomLiftHZero_map31 f x).trans hl.symm))

def liftTableHZeroUpDown31 (L : Table.{u,v,w} k S) :
    liftTableHZeroUp31 L ⋙ liftTableHZeroDown31 L ≅ 𝟭 (Table.OriginalHZeroObj31 L) :=
  NatIso.ofComponents (fun A => Iso.refl A) (by
    intro A B x
    let J := liftTableHZeroUp31 L ⋙ liftTableHZeroDown31 L
    have hr : J.map x ≫ 𝟙 (J.obj B) = J.map x := CategoryTheory.Category.comp_id _
    have hl : 𝟙 A ≫ x = x := CategoryTheory.Category.id_comp _
    have hm : J.map x = x := (liftHZeroEquiv31 L A.val B.val).symm_apply_apply x
    exact hr.trans (hm.trans hl.symm))

#print axioms strictConeHomLiftHZero_map31
#print axioms strictConeHomLiftHZeroIso31
#print axioms liftTableHZeroUpDown31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
