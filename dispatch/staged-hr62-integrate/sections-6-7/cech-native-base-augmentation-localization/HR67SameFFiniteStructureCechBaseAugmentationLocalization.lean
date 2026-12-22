import HigherReconstruction.HR67SameFFiniteStructureCechBaseAugmentationAppLE
import HigherReconstruction.HR67SameFOriginalPrincipalChartLocalization
import Mathlib.RingTheory.Localization.Away.Basic

/-! On the actual principal open of the same affine base, the original
Čech augmentation at each old singleton chart is the localization of
its original scalar map. The base algebra is the existing affine
structure-sheaf algebra, and the target algebra is the actual restriction
to the original cut chart. This is an ordinary statement on all
fractions and does not identify a higher direct image. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X : Scheme.{u}} {R A : CommRingCat.{u}}

def nativeSameFOriginalPrincipalBaseUnitAwayMap (f : X ⟶ Spec R)
    (j : Spec A ⟶ X) [IsOpenImmersion j] (a : R) :
    Γ(Spec R, PrimeSpectrum.basicOpen a) →+*
      Γ(X, nativeSameFPrincipalChartOpen f j.opensRange a) := by
  let V : (Spec R).Opens := PrimeSpectrum.basicOpen a
  let U := j.opensRange
  let T := nativeSameFPrincipalChartOpen f U a
  let p : Γ(X, U) ⟶ Γ(X, T) := X.presheaf.map (homOfLE (inf_le_left : T ≤ U)).op
  let ρ : R ⟶ Γ(X, U) := nativeSameFOpenChartScalarCat f U
  letI : Algebra R Γ(Spec R, V) := StructureSheaf.openAlgebra R (op V)
  letI : IsLocalization.Away a Γ(Spec R, V) := StructureSheaf.IsLocalization.to_basicOpen R a
  letI : Algebra Γ(X, U) Γ(X, T) := p.hom.toAlgebra
  letI : IsLocalization.Away (ρ.hom a) Γ(X, T) :=
    nativeSameFOriginalPrincipalChart_localizes f j a
  exact IsLocalization.Away.map Γ(Spec R, V) Γ(X, T) ρ.hom a

theorem nativeSameFOriginalPrincipalBaseUnit_eq_awayMap (f : X ⟶ Spec R)
    (j : Spec A ⟶ X) [IsOpenImmersion j] (a : R) :
    let V : (Spec R).Opens := PrimeSpectrum.basicOpen a
    let T := nativeSameFPrincipalChartOpen f j.opensRange a
    (f.appLE V T inf_le_right).hom = nativeSameFOriginalPrincipalBaseUnitAwayMap f j a := by
  let V : (Spec R).Opens := PrimeSpectrum.basicOpen a
  let U := j.opensRange
  let T := nativeSameFPrincipalChartOpen f U a
  let p : Γ(X, U) ⟶ Γ(X, T) := X.presheaf.map (homOfLE (inf_le_left : T ≤ U)).op
  let ρ : R ⟶ Γ(X, U) := nativeSameFOpenChartScalarCat f U
  let m : Γ(Spec R, V) ⟶ Γ(X, T) := f.appLE V T inf_le_right
  let b : R ⟶ Γ(Spec R, V) :=
    (Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op
  letI : Algebra R Γ(Spec R, V) := StructureSheaf.openAlgebra R (op V)
  letI : IsLocalization.Away a Γ(Spec R, V) := StructureSheaf.IsLocalization.to_basicOpen R a
  letI : Algebra Γ(X, U) Γ(X, T) := p.hom.toAlgebra
  letI : IsLocalization.Away (ρ.hom a) Γ(X, T) :=
    nativeSameFOriginalPrincipalChart_localizes f j a
  change m.hom = IsLocalization.Away.map Γ(Spec R, V) Γ(X, T) ρ.hom a
  apply IsLocalization.ringHom_ext (Submonoid.powers a)
  rw [IsLocalization.Away.map, IsLocalization.map_comp]
  have hbase : algebraMap R Γ(Spec R, V) = b.hom :=
    congrArg (fun t : R ⟶ Γ(Spec R, V) => t.hom) (Scheme.toOpen_eq R V)
  have hs : b ≫ m = ρ ≫ p := nativeSameFOriginalOpenBaseUnit_numerator_appLE f U V
  change m.hom.comp (algebraMap R Γ(Spec R, V)) = p.hom.comp ρ.hom
  rw [hbase]
  exact congrArg (fun t : R ⟶ Γ(X, T) => t.hom) hs

theorem nativeSameFFiniteStructureCechBaseSheafAugmentation_proj_principal
    [CompactSpace X] (f : X ⟶ Spec R) (i : Fin (nativeSameFFiniteAffineSize X))
    (a : R) (b : Γ(Spec R, PrimeSpectrum.basicOpen a)) :
    let F := nativeSameFActualModuleDirectImageFunctor f
    let s := nativeActualCechZeroSlot i
    let U := nativeActualCechZeroOpen (nativeSameFFiniteAffineOpen X) s
    let j := nativeSameFFiniteAffineOldIncl X i
    letI : IsOpenImmersion j := nativeSameFFiniteAffineOldIncl_open X i
    let V : (Spec R).Opens := PrimeSpectrum.basicOpen a
    let W := f ⁻¹ᵁ V
    let Z := U ⊓ W
    let T := nativeSameFPrincipalChartOpen f j.opensRange a
    let h : Z = T := congrArg (fun O : X.Opens => O ⊓ W)
      (nativeActualCechZeroOpen_mk (nativeSameFFiniteAffineOpen X) i)
    let k := X.presheaf.map (eqToHom h.symm).op
    let p := F.map (nativeSameFFiniteStructureCechSheafProj X 0 s)
    let u := nativeSameFFiniteStructureCechBaseSheafAugmentation f
    k.hom ((nativeSameFOriginalOpenBaseUnitRangeRead f U V).hom
        ((p.val.app (op V)).hom ((u.val.app (op V)).hom b))) =
      nativeSameFOriginalPrincipalBaseUnitAwayMap f j a b := by
  let s := nativeActualCechZeroSlot i
  let U := nativeActualCechZeroOpen (nativeSameFFiniteAffineOpen X) s
  let j := nativeSameFFiniteAffineOldIncl X i
  letI : IsOpenImmersion j := nativeSameFFiniteAffineOldIncl_open X i
  let V : (Spec R).Opens := PrimeSpectrum.basicOpen a
  let W := f ⁻¹ᵁ V
  let Z := U ⊓ W
  let T := nativeSameFPrincipalChartOpen f j.opensRange a
  let h : Z = T := congrArg (fun O : X.Opens => O ⊓ W)
    (nativeActualCechZeroOpen_mk (nativeSameFFiniteAffineOpen X) i)
  let k := X.presheaf.map (eqToHom h.symm).op
  have h₀ := congrArg (fun x : Γ(X, Z) => k.hom x)
    (nativeSameFFiniteStructureCechBaseSheafAugmentation_proj_appLE f s V b)
  have h₁ : f.appLE V Z (inf_le_right : Z ≤ W) ≫ k =
      f.appLE V T (inf_le_right : T ≤ W) :=
    f.appLE_map (inf_le_right : Z ≤ W) (eqToHom h.symm).op
  have h₂ := congrArg (fun t : Γ(Spec R, V) ⟶ Γ(X, T) => t.hom b) h₁
  have h₃ := congrArg (fun t : Γ(Spec R, V) →+* Γ(X, T) => t b)
    (nativeSameFOriginalPrincipalBaseUnit_eq_awayMap f j a)
  exact h₀.trans (h₂.trans h₃)

#print axioms nativeSameFOriginalPrincipalBaseUnitAwayMap
#print axioms nativeSameFOriginalPrincipalBaseUnit_eq_awayMap
#print axioms nativeSameFFiniteStructureCechBaseSheafAugmentation_proj_principal
end HigherReconstruction.D5ActualAffine
end
