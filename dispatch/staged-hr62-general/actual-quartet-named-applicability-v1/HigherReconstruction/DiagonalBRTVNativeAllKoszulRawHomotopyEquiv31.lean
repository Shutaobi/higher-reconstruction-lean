import HigherReconstruction.DiagonalBRTVNativeAllKoszulRawHomotopyFunctors31

/-! Exact H⁰ of the same all-bounded strict dg category is the actual
native homotopy category. The two comparison squares are checked on
every strict representative in the two original quotients. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable (F)
local notation "D" => Table.OriginalHZeroObj31 (actualKoszulCohsTable31 F)
local notation "K" => NativeKoszulHomotopyCat31 F

def nativeAllKoszulRawHomotopyUnit31 :
    𝟭 (D) ≅ nativeAllKoszulHZeroToHomotopy31 F ⋙ nativeAllKoszulHomotopyToHZero31 F :=
  NatIso.ofComponents (fun A => Iso.refl (show D from ⟨A.val⟩)) (by
    intro X Y z
    obtain ⟨f,rfl⟩ := nativeAllKoszulSourceStrictClass_surj31 (A:=X.val) (B:=Y.val) z
    let G := nativeAllKoszulHomotopyToHZero31 F
    have h : (nativeAllKoszulHZeroToHomotopy31 F ⋙ G).map (Table.degreeZero (nativeAllKoszulSourceStrictCycle31 f)) =
        Table.degreeZero (nativeAllKoszulSourceStrictCycle31 f) :=
      (congrArg (fun t => G.map t) (nativeAllKoszulHZeroToHomotopyClass_read31 f)).trans
        (nativeAllKoszulHomotopyToHZero_read31 F f)
    simpa only [Iso.refl_hom,CategoryTheory.Category.comp_id,CategoryTheory.Category.id_comp] using h.symm)

def nativeAllKoszulRawHomotopyCounit31 :
    nativeAllKoszulHomotopyToHZero31 F ⋙ nativeAllKoszulHZeroToHomotopy31 F ≅ 𝟭 (K) :=
  NatIso.ofComponents (fun A => Iso.refl (show K from ⟨A.as⟩)) (by
    intro X Y z
    have h : (nativeAllKoszulHomotopyToHZero31 F ⋙ nativeAllKoszulHZeroToHomotopy31 F).map z = z := by
      refine CategoryTheory.Quotient.induction (nativeKoszulHomotopyRel31 F)
        (P:=fun {_ _} f => (nativeAllKoszulHomotopyToHZero31 F ⋙ nativeAllKoszulHZeroToHomotopy31 F).map f = f)
        (fun {_ _} f => nativeAllKoszulHZeroToHomotopyClass_read31 f) z
    simpa only [Iso.refl_hom,CategoryTheory.Category.comp_id,CategoryTheory.Category.id_comp] using h)

def nativeAllKoszulRawHomotopyEquiv31 : D ≌ K :=
  CategoryTheory.Equivalence.mk (nativeAllKoszulHZeroToHomotopy31 F)
    (nativeAllKoszulHomotopyToHZero31 F) (nativeAllKoszulRawHomotopyUnit31 F) (nativeAllKoszulRawHomotopyCounit31 F)

#print axioms nativeAllKoszulRawHomotopyUnit31
#print axioms nativeAllKoszulRawHomotopyCounit31
#print axioms nativeAllKoszulRawHomotopyEquiv31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
