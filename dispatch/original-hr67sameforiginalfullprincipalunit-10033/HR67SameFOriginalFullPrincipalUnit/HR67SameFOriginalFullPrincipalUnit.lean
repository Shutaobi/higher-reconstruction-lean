import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.RingTheory.Localization.Away.Basic

/-! The degree-zero unit on the whole original inverse image of each
principal base open. The named localization input is Stacks 01P7 on
that source, with the actual structure restriction as algebra map.
The top section iso is the established original f.appTop. Naturality
forces the resulting localization iso to be the actual f.app; there
is no assertion about positive direct images or a closed fibre. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u

variable {X : Scheme.{u}} {R : CommRingCat.{u}}

theorem nativeSameFOriginalPrincipal_preimage_full (f : X ⟶ Spec R) (a : R) :
    f ⁻¹ᵁ (PrimeSpectrum.basicOpen a) =
      X.basicOpen (((Scheme.ΓSpecIso R).inv ≫ f.appTop).hom a) := by
  calc
    _ = f ⁻¹ᵁ ((Spec R).basicOpen ((Scheme.ΓSpecIso R).inv.hom a)) :=
      congrArg (fun V : (Spec R).Opens => f ⁻¹ᵁ V)
        (AlgebraicGeometry.basicOpen_eq_of_affine a).symm
    _ = _ := Scheme.preimage_basicOpen_top f ((Scheme.ΓSpecIso R).inv.hom a)

theorem nativeSameFOriginalPrincipalUnit_app_isIso
    (f : X ⟶ Spec R) (topIso : IsIso f.appTop) (a : R)
    (loc :
      let V : (Spec R).Opens := PrimeSpectrum.basicOpen a
      let W := f ⁻¹ᵁ V
      let res : Γ(X, ⊤) ⟶ Γ(X, W) := X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op
      letI : Algebra Γ(X, ⊤) Γ(X, W) := res.hom.toAlgebra
      IsLocalization.Away (((Scheme.ΓSpecIso R).inv ≫ f.appTop).hom a) Γ(X, W)) :
    IsIso (f.app (PrimeSpectrum.basicOpen a)) := by
  letI : IsIso f.appTop := topIso
  let V : (Spec R).Opens := PrimeSpectrum.basicOpen a
  let W := f ⁻¹ᵁ V
  let P := Γ(X, (⊤ : X.Opens))
  let S := Γ(Spec R, V)
  let T := Γ(X, W)
  let i : op (⊤ : (Spec R).Opens) ⟶ op V := (homOfLE (le_top : V ≤ ⊤)).op
  let k : op (⊤ : X.Opens) ⟶ op W := (homOfLE (le_top : W ≤ ⊤)).op
  let res : P ⟶ T := X.presheaf.map k
  let e : R ≃+* P :=
    ((Scheme.ΓSpecIso R).symm ≪≫ asIso f.appTop).commRingCatIsoToRingEquiv
  letI : Algebra R S := StructureSheaf.openAlgebra R (op V)
  letI : IsLocalization.Away a S := StructureSheaf.IsLocalization.to_basicOpen R a
  letI : Algebra P T := res.hom.toAlgebra
  letI : IsLocalization.Away (e a) T := by
    change IsLocalization.Away (((Scheme.ΓSpecIso R).inv ≫ f.appTop).hom a) T
    exact loc
  have hm : (Submonoid.powers a).map e.toMonoidHom = Submonoid.powers (e a) :=
    Submonoid.map_powers e.toMonoidHom a
  let E : S ≃+* T := IsLocalization.ringEquivOfRingEquiv S T e hm
  have hk : ((TopologicalSpace.Opens.map f.base).map i.unop).op = k := Subsingleton.elim _ _
  have hn : (Spec R).presheaf.map i ≫ f.app V = f.appTop ≫ res := by
    have h := f.naturality i
    rw [hk] at h
    exact h
  have hbase : algebraMap R S =
      (((Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.map i) : R ⟶ S).hom :=
    congrArg (fun g : R ⟶ S => g.hom) (Scheme.toOpen_eq R V)
  have hcomp : ((Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.map i) ≫ f.app V =
      ((Scheme.ΓSpecIso R).inv ≫ f.appTop) ≫ res := by
    rw [Category.assoc, hn, ← Category.assoc]
  have hnum (z : R) : (f.app V).hom ((algebraMap R S) z) = (algebraMap P T) (e z) := by
    rw [hbase]
    exact congrArg (fun g : R ⟶ T => g.hom z) hcomp
  have hRing : (f.app V).hom = E.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers a)
    apply RingHom.ext
    intro z
    change (f.app V).hom ((algebraMap R S) z) = E ((algebraMap R S) z)
    exact (hnum z).trans
      (IsLocalization.ringEquivOfRingEquiv_eq (S := S) (Q := T) hm z).symm
  have hcat : f.app V = E.toCommRingCatIso.hom := CommRingCat.hom_ext hRing
  change IsIso (f.app V)
  rw [hcat]
  infer_instance

#print axioms nativeSameFOriginalPrincipal_preimage_full
#print axioms nativeSameFOriginalPrincipalUnit_app_isIso
end HigherReconstruction.D5ActualAffine
end
