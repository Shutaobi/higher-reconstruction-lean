import D5ActualContractionTopSectionsRestrictBase
import D5ActualContractionOpenRingFromChart
import D5ActualStructureModuleFiniteProjective

/-! A scalar on the actual affine cut can be cleared back in the
global structure ring, not just in that cut. The two denominators
come from (1) R's localization on the cut and (2) the kernel of the
actual restriction of O on this same scheme. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {R : CommRingCat.{u}}

def nativeActualStructureCutRingLocalization
    (π : X ⟶ Spec R) (W : X.Opens) (a : R) : Prop :=
  let D : CommRingCat.{u} := X.presheaf.obj (op W)
  letI : Algebra R D := (show R →+* D from nativeActualOpenBaseScalar
    (nativeActualContractionGammaHom π) W).toAlgebra
  IsLocalization (Submonoid.powers a) D

def nativeActualStructureCutSectionsLocalization
    (π : X ⟶ Spec R) (W : X.Opens) (a : R) : Prop :=
  let O := nativeStructureModule X
  letI : Module R (NativeActualGlobalSections O) :=
    nativeActualGlobalSectionBaseModule (nativeActualContractionGammaHom π) O
  letI : Module R (chartSections W O) := nativeActualContractionSectionModule π W O
  IsLocalizedModule (Submonoid.powers a) (nativeActualContractionTopSectionRestrict π W O)

theorem nativeActualContractionGamma_injective_of_scalarCut
    (π : X ⟶ Spec R) (W : X.Opens) (a : R)
    (ringLoc : nativeActualStructureCutRingLocalization π W a)
    (powers : ∀ n : ℕ, Function.Injective (a ^ n * ·)) :
    Function.Injective (nativeActualContractionGammaHom π) := by
  let D : CommRingCat.{u} := X.presheaf.obj (op W)
  let f := nativeActualContractionGammaHom π
  let q : chartRing (⊤ : X.Opens) →+* D := nativeActualOpenRingRestriction ⊤ W le_top
  letI : Algebra R D := (nativeActualOpenBaseScalar f W).toAlgebra
  letI : IsLocalization (Submonoid.powers a) D := ringLoc
  intro x y e
  have h : algebraMap R D x = algebraMap R D y := congrArg q e
  obtain ⟨s, hs⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers a) D).mp h
  obtain ⟨n, hn⟩ := s.property
  have hn' : a ^ n = (s : R) := hn
  exact powers n ((congrArg (fun r : R => r * x) hn').trans
    (hs.trans (congrArg (fun r : R => r * y) hn'.symm)))

theorem nativeActualContractionGamma_clear_of_scalarCut
    (π : X ⟶ Spec R) (W : X.Opens) (a : R)
    (ringLoc : nativeActualStructureCutRingLocalization π W a)
    (sectionLoc : nativeActualStructureCutSectionsLocalization π W a)
    (x : X.presheaf.obj (op (⊤ : X.Opens))) :
    ∃ (n : ℕ) (r : R), nativeActualContractionGammaHom π r =
      nativeActualContractionGammaHom π (a ^ n) * x := by
  let S := Submonoid.powers a
  let A : CommRingCat.{u} := X.presheaf.obj (op (⊤ : X.Opens))
  let D : CommRingCat.{u} := X.presheaf.obj (op W)
  let O := nativeStructureModule X
  let f : R →+* A := nativeActualContractionGammaHom π
  let q : A →+* D := nativeActualOpenRingRestriction ⊤ W le_top
  letI : Algebra R D := (nativeActualOpenBaseScalar f W).toAlgebra
  letI : IsLocalization S D := ringLoc
  letI : Module R A := nativeActualGlobalSectionBaseModule f O
  letI : Module R D := nativeActualContractionSectionModule π W O
  let lin : A →ₗ[R] D := nativeActualContractionTopSectionRestrict π W O
  letI : IsLocalizedModule S lin := sectionLoc
  obtain ⟨⟨u, s⟩, hu⟩ := IsLocalization.surj S (q x)
  change q x * q (f (s : R)) = q (f u) at hu
  have he : lin (f u) = lin (f (s : R) * x) := by
    change q (f u) = q (f (s : R) * x)
    rw [map_mul]
    exact hu.symm.trans (mul_comm _ _)
  obtain ⟨t, ht⟩ := (IsLocalizedModule.eq_iff_exists S lin).mp he
  change f (t : R) * f u = f (t : R) * (f (s : R) * x) at ht
  obtain ⟨m, hm⟩ := s.property
  obtain ⟨n, hn⟩ := t.property
  refine ⟨n + m, (t : R) * u, ?_⟩
  change f ((t : R) * u) = f (a ^ (n + m)) * x
  have hm' : a ^ m = (s : R) := hm
  have hn' : a ^ n = (t : R) := hn
  calc
    _ = f (t : R) * f u := map_mul f _ _
    _ = (f (t : R) * f (s : R)) * x := ht.trans (mul_assoc _ _ _).symm
    _ = f ((t : R) * (s : R)) * x := congrArg (fun z : A => z * x) (map_mul f _ _).symm
    _ = _ := congrArg (fun z : R => f z * x)
      ((congrArg₂ (fun r l : R => r * l) hn'.symm hm'.symm).trans (pow_add a n m).symm)

#print axioms nativeActualContractionGamma_injective_of_scalarCut
#print axioms nativeActualContractionGamma_clear_of_scalarCut
end HigherReconstruction.D5ActualAffine
end
