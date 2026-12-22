import HROriginalKMMarkedP1TestMap
import HROriginalKMAffineSpecRead

/-! Converse to the standard line gluing test for actual scheme maps:
same mark reads the same coordinate; opposite marks read units with
product 1, as seen in the literal cartesian principal overlap. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open HROriginalKMAffineSpecRead HROriginalKMPrincipalRingScheme
universe u
variable {R A : Type u} [CommRing R] [CommRing A] (p : R →+* A)
variable (x y : A)

theorem lineTestChart_sameMark_coordinate (b : Bool)
    (h : lineTestChart p x ≫ lineInclude R b = lineTestChart p y ≫ lineInclude R b) : x = y := by
  letI : IsOpenImmersion (lineInclude R b) := lineInclude_isOpen R b
  have he : lineTestChart p x = lineTestChart p y := (cancel_mono (lineInclude R b)).mp h
  have hm : CommRingCat.ofHom (lineRead p x) = CommRingCat.ofHom (lineRead p y) :=
    nativeSpecMap_injective he
  have hx := congrArg (fun f : CommRingCat.of (LineAffineRing R) ⟶ CommRingCat.of A => f.hom (lineX R)) hm
  exact (lineRead_x p x).symm.trans (hx.trans (lineRead_x p y))

theorem lineTestChart_crossMark_coordinate
    (h : lineTestChart p x ≫ lineInclude R false = lineTestChart p y ≫ lineInclude R true) :
    x * y = 1 := by
  let ℓ : Spec (CommRingCat.of A) ⟶ lineCommon R :=
    (lineChart_pair R).lift (lineTestChart p x) (lineTestChart p y) h
  let t : CommRingCat.of (LineCommonRing R) ⟶ CommRingCat.of A := nativeSpecMapRead ℓ
  have hL : ℓ ≫ Spec.map (CommRingCat.ofHom (lineCommonRead R)) = Spec.map (CommRingCat.ofHom (lineRead p x)) :=
    (lineChart_pair R).lift_fst _ _ _
  have hR : ℓ ≫ Spec.map (CommRingCat.ofHom (lineOtherRead R)) = Spec.map (CommRingCat.ofHom (lineRead p y)) :=
    (lineChart_pair R).lift_snd _ _ _
  have htL : CommRingCat.ofHom (lineCommonRead R) ≫ t = CommRingCat.ofHom (lineRead p x) := by
    have e := congrArg (fun f : Spec (CommRingCat.of A) ⟶ lineAffine R => nativeSpecMapRead f) hL
    simpa only [nativeSpecMapRead_comp, nativeSpecMapRead_specMap, t] using e
  have htR : CommRingCat.ofHom (lineOtherRead R) ≫ t = CommRingCat.ofHom (lineRead p y) := by
    have e := congrArg (fun f : Spec (CommRingCat.of A) ⟶ lineAffine R => nativeSpecMapRead f) hR
    simpa only [nativeSpecMapRead_comp, nativeSpecMapRead_specMap, t] using e
  have hx : t.hom (lineCommonRead R (lineX R)) = x :=
    (congrArg (fun f : CommRingCat.of (LineAffineRing R) ⟶ CommRingCat.of A => f.hom (lineX R)) htL).trans
      (lineRead_x p x)
  have hy' : t.hom (lineOtherRead R (lineX R)) = y :=
    (congrArg (fun f : CommRingCat.of (LineAffineRing R) ⟶ CommRingCat.of A => f.hom (lineX R)) htR).trans
      (lineRead_x p y)
  have hy : t.hom (lineCommonInv R) = y := by
    rw [lineOtherRead_x] at hy'
    exact hy'
  have e := congrArg t.hom (lineCommon_mul_inv R)
  rwa [map_mul, map_one, hx, hy] at e

theorem lineTestChart_differentMark_coordinate (a b : Bool) (hab : a ≠ b)
    (h : lineTestChart p x ≫ lineInclude R a = lineTestChart p y ≫ lineInclude R b) :
    x * y = 1 := by
  cases a <;> cases b
  · exact False.elim (hab rfl)
  · exact lineTestChart_crossMark_coordinate p x y h
  · exact (mul_comm _ _).trans (lineTestChart_crossMark_coordinate p y x h.symm)
  · exact False.elim (hab rfl)

#print axioms lineTestChart_sameMark_coordinate
#print axioms lineTestChart_crossMark_coordinate
#print axioms lineTestChart_differentMark_coordinate
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
