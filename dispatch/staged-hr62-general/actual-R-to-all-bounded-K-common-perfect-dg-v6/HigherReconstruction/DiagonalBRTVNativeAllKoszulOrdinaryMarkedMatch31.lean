import HigherReconstruction.DiagonalBRTVNativeAllKoszulOrdinaryLocalization31

/-! Actual perfect-cone ordinary arrows, including the selected
stalk arrow, produce genuine marked matches in the common dg
model. Use the same canonical ordinary factorization, not an
object-only assignment of marks. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (Q : NativeAllKoszulPerfectFree31 s)
set_option maxRecDepth 4700

theorem nativeAllKoszulOrdinaryIngress_isIso_of_native31 (h : NativeAllKoszulPublishedVerdier31 s Q)
    {A B : KoszulBounded31 F} (f : A ⟶ B)
    (hf : IsIso ((q31 F ⋙ qKoszulPerf31 s).map f)) :
    IsIso ((nativeAllKoszulOrdinaryIngress31 s Q).map f) := by
  let J := nativeAllKoszulOrdinaryIngress31 s Q
  let C := q31 F ⋙ qKoszulPerf31 s
  let E := nativeAllKoszulOrdinaryExactEquiv31 s Q h
  let e := nativeAllKoszulOrdinaryExactEquiv_fac31 s Q h
  letI : IsIso (C.map f) := hf
  have hn : E.functor.map (J.map f) ≫ e.hom.app B = e.hom.app A ≫ C.map f :=
    e.hom.naturality f
  have he : E.functor.map (J.map f) = (e.hom.app A ≫ C.map f) ≫ e.inv.app B := by
    calc
      _ = (E.functor.map (J.map f) ≫ e.hom.app B) ≫ e.inv.app B := by
        simp [CategoryTheory.Category.assoc]
      _ = _ := congrArg (fun g => g ≫ e.inv.app B) hn
  letI : IsIso (E.functor.map (J.map f)) := he.symm ▸
    inferInstanceAs (IsIso ((e.hom.app A ≫ C.map f) ≫ e.inv.app B))
  exact isIso_of_reflects_iso (J.map f) E.functor

theorem nativeAllKoszulOrdinaryIngress_restrictedPerfect_isIso31
    (h : NativeAllKoszulPublishedVerdier31 s Q) {A B : BoundedCoh R}
    (f : A ⟶ B) (hf : perfectCone31 R f) :
    IsIso ((nativeAllKoszulOrdinaryIngress31 s Q).map (nativeKoszulHom31 s f)) := by
  let p := (qPerf31 R).map ((qAc R).map f)
  letI : IsIso p := Localization.inverts (qPerf31 R) (perfectConeDerived31 R)
    ((qAc R).map f) ((perfectCone31 R).map_mem_map (qAc R) f hf)
  have hi : IsIso ((nativeKoszulAfterPerf31 s).map p) := inferInstance
  exact nativeAllKoszulOrdinaryIngress_isIso_of_native31 s Q h (nativeKoszulHom31 s f)
    (nativeKoszulAfterPerf_map31 s f ▸ hi)

def nativeAllKoszulOrdinaryIngress_restrictedPerfect_match31
    (h : NativeAllKoszulPublishedVerdier31 s Q) {A B : BoundedCoh R}
    (f : A ⟶ B) (hf : perfectCone31 R f) :
    Q.dg.Match (nativeKoszulObj31 s A) (nativeKoszulObj31 s B) := by
  let J := nativeAllKoszulOrdinaryIngress31 s Q
  letI : IsIso (J.map (nativeKoszulHom31 s f)) :=
    nativeAllKoszulOrdinaryIngress_restrictedPerfect_isIso31 s Q h f hf
  let i := asIso (J.map (nativeKoszulHom31 s f))
  exact
    ⟨DiagonalClasses.pick _ 0 i.hom,DiagonalClasses.pick _ 0 i.inv,
      by simpa only [Table.degreeZero,DiagonalClasses.cls_pick] using i.hom_inv_id,
      by simpa only [Table.degreeZero,DiagonalClasses.cls_pick] using i.inv_hom_id⟩

theorem nativeAllKoszulOrdinaryIngress_restrictedPerfect_matchClass31
    (h : NativeAllKoszulPublishedVerdier31 s Q) {A B : BoundedCoh R}
    (f : A ⟶ B) (hf : perfectCone31 R f) :
    Table.degreeZero (nativeAllKoszulOrdinaryIngress_restrictedPerfect_match31 s Q h f hf).f =
      (nativeAllKoszulOrdinaryIngress31 s Q).map (nativeKoszulHom31 s f) :=
  DiagonalClasses.cls_pick _

#print axioms nativeAllKoszulOrdinaryIngress_isIso_of_native31
#print axioms nativeAllKoszulOrdinaryIngress_restrictedPerfect_isIso31
#print axioms nativeAllKoszulOrdinaryIngress_restrictedPerfect_match31
#print axioms nativeAllKoszulOrdinaryIngress_restrictedPerfect_matchClass31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
