import HigherReconstruction.DiagonalBRTVNativeAllKoszulHZeroToHomotopyFunctor31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulRawHZeroToFirst31
import HigherReconstruction.DiagonalBRTVActualKoszulHomotopyQuotient31

/-! Both actual functors on raw native H⁰ read the same chosen strict
representative. Taking its native homotopy class and then localizing gives
its q31 arrow. The comparison neither assumes nor constructs homotopy
equivalence or any perfect localization. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}

theorem nativeAllKoszulHZeroToHomotopyClass_afterFirst31 {A B : KoszulBounded31 F}
    (z : (actualKoszulCohsTable31 F).Hom A B 0) :
    (nativeKoszulHomotopyToDerived31 F).map (nativeAllKoszulHZeroToHomotopyClass31 z) =
      nativeAllKoszulRawHZeroToFirstClass31 z := by
  let f : A ⟶ B := Classical.choose (nativeAllKoszulSourceStrictClass_surj31 (A:=A) (B:=B) z)
  change (nativeKoszulHomotopyToDerived31 F).map ((nativeKoszulHomotopyProjection31 F).map f) =
    (q31 F).map f
  exact nativeKoszulHomotopyToDerived_map31 (F:=F) f

variable (F)

def nativeAllKoszulHZeroToHomotopy_afterFirstIso31 :
    nativeAllKoszulHZeroToHomotopy31 F ⋙ nativeKoszulHomotopyToDerived31 F ≅
      nativeAllKoszulRawHZeroToFirst31 F := by
  let H := nativeAllKoszulHZeroToHomotopy31 F ⋙ nativeKoszulHomotopyToDerived31 F
  let G := nativeAllKoszulRawHZeroToFirst31 F
  refine NatIso.ofComponents (fun A => ?_) ?_
  · change (q31 F).obj A.val ≅ (q31 F).obj A.val
    exact Iso.refl _
  · intro A B z
    have hz : H.map z = G.map z :=
      nativeAllKoszulHZeroToHomotopyClass_afterFirst31 (A:=A.val) (B:=B.val) z
    change H.map z ≫ 𝟙 (G.obj B) = 𝟙 (G.obj A) ≫ G.map z
    simpa only [Category.comp_id, Category.id_comp] using hz

#print axioms nativeAllKoszulHZeroToHomotopyClass_afterFirst31
#print axioms nativeAllKoszulHZeroToHomotopy_afterFirstIso31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
