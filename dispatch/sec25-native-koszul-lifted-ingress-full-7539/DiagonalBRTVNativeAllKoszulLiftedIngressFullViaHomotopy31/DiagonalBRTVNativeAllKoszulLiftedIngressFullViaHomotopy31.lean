import HigherReconstruction.DiagonalBRTVNativeAllKoszulLiftHZeroFirstFac31

/-! Fullness of the original lifted H⁰ ingress via the same native
homotopy quotient. This does not transport individual raw map carriers. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian
universe u v w a b c

private theorem nativeFunctorFullOfFaithfulAfterIso31
    {C : Type u} {D : Type v} {B : Type w}
    [CategoryTheory.Category.{a} C] [CategoryTheory.Category.{b} D]
    [CategoryTheory.Category.{c} B]
    (S : C ⥤ D) (E : D ⥤ B) (P : C ⥤ B)
    [E.Faithful] [P.Full] (η : S ⋙ E ≅ P) : S.Full where
  map_surjective := by
    intro X Y x
    let i := η.app X
    let j := η.app Y
    obtain ⟨f, hf⟩ := P.map_surjective (i.inv ≫ E.map x ≫ j.hom)
    refine ⟨f, E.map_injective ?_⟩
    apply (cancel_mono j.hom).mp
    have hn := η.hom.naturality f
    change E.map (S.map f) ≫ j.hom = i.hom ≫ P.map f at hn
    calc
      E.map (S.map f) ≫ j.hom = i.hom ≫ P.map f := hn
      _ = i.hom ≫ (i.inv ≫ E.map x ≫ j.hom) :=
        congrArg (fun t => i.hom ≫ t) hf
      _ = _ := by
        rw [← CategoryTheory.Category.assoc, i.hom_inv_id,
          CategoryTheory.Category.id_comp]

theorem nativeAllKoszulFullRawLiftedHZero_full31 {k I : Type u} [Field k]
    (F : P k I) : (nativeAllKoszulFullRawLiftedHZero31 F).Full :=
  nativeFunctorFullOfFaithfulAfterIso31
    (nativeAllKoszulFullRawLiftedHZero31 F)
    (nativeAllKoszulLiftHZeroHomotopyEquiv31 F).functor
    (nativeKoszulHomotopyProjection31 F)
    (nativeAllKoszulLiftHZeroHomotopyFac31 F)

#print axioms nativeFunctorFullOfFaithfulAfterIso31
#print axioms nativeAllKoszulFullRawLiftedHZero_full31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
