import HigherReconstruction.DiagonalBRTVTableHomLiftEquivalence31
import HigherReconstruction.DiagonalBRTVTableHomLiftOriginalHZero31

/-! The two concrete ordinary Hom-up functors lift the same
original closed representatives. The readback is an exact equality
on all literal H⁰ arrows. Its natural isomorphism uses identity components. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open CategoryTheory
open DiagonalClasses (exacts cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} (L : Table.{u,v,w} k S)

theorem liftTableHZeroUp_map_eq_original31 {A B : Table.OriginalHZeroObj31 L} (f : A ⟶ B) :
    (liftTableHZeroUp31 L).map f = (liftOriginalHZeroFunctor31 L).map f := by
  obtain ⟨z,rfl⟩ := (exacts (L.hom A.val B.val) 0).mkQ_surjective f
  change liftHZeroEquiv31 L A.val B.val (cls (L.hom A.val B.val) 0 z) =
    liftHGradeEquiv31 (L.hom A.val B.val) 0 (cls (L.hom A.val B.val) 0 z)
  rw [liftHZeroEquiv31_cls,liftHGradeEquiv31_cls]
  rfl

def liftTableHZeroUp_iso_liftOriginal31 :
    liftTableHZeroUp31 L ≅ liftOriginalHZeroFunctor31 L :=
  NatIso.ofComponents (fun A => Iso.refl (⟨A.val⟩ : Table.OriginalHZeroObj31 (liftTable L))) (by
    intro A B f
    let P := liftTableHZeroUp31 L
    let Q := liftOriginalHZeroFunctor31 L
    have he : P.map f ≫ 𝟙 (P.obj B) = P.map f := CategoryTheory.Category.comp_id _
    have hd : 𝟙 (Q.obj A) ≫ Q.map f = Q.map f := CategoryTheory.Category.id_comp _
    exact he.trans ((liftTableHZeroUp_map_eq_original31 L f).trans hd.symm))

#print axioms liftTableHZeroUp_map_eq_original31
#print axioms liftTableHZeroUp_iso_liftOriginal31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
