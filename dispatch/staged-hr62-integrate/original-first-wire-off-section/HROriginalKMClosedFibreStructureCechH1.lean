import HROriginalKMClosedFibreStructureCechDifferentials
import HROriginalKMClosedFibreOrdinaryCechH1

/-! The actual structure-sheaf sections on every face of the
original cover give an exact degree-one Čech row. This is an
internal affine Čech statement. Alternating Čech comparison
(Stacks 01FM) and affine comparison (Stacks 01XD) are separate
standard external inputs for derived sheaf cohomology. -/
open CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre
open HROriginalKMClosedAdjacentVPair HROriginalKMClosedVSpecialization HROriginalKMOriginalFieldFibrePairs
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

private theorem structureIso_hom_inv {A B : CommRingCat.{u}} (e : A ≅ B) (x : B) :
    e.hom.hom (e.inv.hom x) = x := congrArg (fun f : B ⟶ B => f.hom x) e.inv_hom_id

private theorem structureIso_injective {A B : CommRingCat.{u}} (e : A ≅ B) : Function.Injective e.hom.hom := by
  intro x y h
  have hx : e.inv.hom (e.hom.hom x) = x := congrArg (fun f : A ⟶ A => f.hom x) e.hom_inv_id
  have hy : e.inv.hom (e.hom.hom y) = y := congrArg (fun f : A ⟶ A => f.hom y) e.hom_inv_id
  exact hx.symm.trans ((congrArg e.inv.hom h).trans hy)

def ClosedFibreStructureCechZero : Type u := ∀ a : Option (Fin 5), closedStructuralChartSections K c i hi a

structure ClosedFibreStructureCechOne where
  vv : ∀ a b : Fin 5, a < b → closedStructuralPairSections K c i hi (some a) (some b)
  sixth : ∀ a : Fin 5, closedStructuralPairSections K c i hi (some a) none

def ClosedFibreStructureCechCocycle (z : ClosedFibreStructureCechOne K c i hi) : Prop :=
  (∀ a b d (hab : a<b) (hbd : b<d), closedStructureCech_d1 K c i hi (some a) (some b) (some d)
    (z.vv a b hab) (z.vv a d (lt_trans hab hbd)) (z.vv b d hbd) = 0) ∧
  (∀ a b (hab : a<b), closedStructureCech_d1 K c i hi (some a) (some b) none
    (z.vv a b hab) (z.sixth a) (z.sixth b) = 0)

def closedFibreStructureCechOne_coordinates (z : ClosedFibreStructureCechOne K c i hi) :
    ActualClosedFibreCechOne K c i hi where
  vv a b h := (closedStructureCechPairIso K c i hi (some a) (some b)).hom.hom (z.vv a b h)
  sixth a := (closedStructureCechPairIso K c i hi (some a) none).hom.hom (z.sixth a)

def closedFibreStructureCechZero_ofCoordinates (p : ActualClosedFibreCechZero K c i hi) :
    ClosedFibreStructureCechZero K c i hi
  | none => (closedStructureCechChartIso K c i hi none).inv.hom p.sixth
  | some a => (closedStructureCechChartIso K c i hi (some a)).inv.hom (p.v a)

theorem publishedClosedFibreStructureSectionsCechH1_zero (z : ClosedFibreStructureCechOne K c i hi)
    (hz : ClosedFibreStructureCechCocycle K c i hi z) :
    ∃ p : ClosedFibreStructureCechZero K c i hi,
      (∀ a b (hab : a<b), closedStructureCech_d0 K c i hi (some a) (some b) (p (some a)) (p (some b)) = z.vv a b hab) ∧
      (∀ a, closedStructureCech_d0 K c i hi (some a) none (p (some a)) (p none) = z.sixth a) := by
  let w := closedFibreStructureCechOne_coordinates K c i hi z
  have hw : PublishedClosedFibreNativeTripleCocycle K c i hi w := by
    refine ⟨?_,?_⟩
    · intro a b d hab hbd
      exact closedStructureCech_d1_zero_implies_nativeTriple K c i hi (some a) (some b) (some d)
        (z.vv a b hab) (z.vv a d (lt_trans hab hbd)) (z.vv b d hbd) (hz.1 a b d hab hbd)
    · intro a b hab
      exact closedStructureCech_d1_zero_implies_nativeTriple K c i hi (some a) (some b) none
        (z.vv a b hab) (z.sixth a) (z.sixth b) (hz.2 a b hab)
  obtain ⟨v,hv,hs⟩ := publishedClosedFibre_ordinaryCechH1_zero K c i hi w hw
  let p := closedFibreStructureCechZero_ofCoordinates K c i hi v
  refine ⟨p,?_,?_⟩
  · intro a b hab
    apply structureIso_injective (closedStructureCechPairIso K c i hi (some a) (some b))
    rw [closedStructureCech_d0_read]
    have h₀ : (closedStructureCechChartIso K c i hi (some a)).hom.hom (p (some a)) = v.v a :=
      structureIso_hom_inv _ _
    have h₁ : (closedStructureCechChartIso K c i hi (some b)).hom.hom (p (some b)) = v.v b :=
      structureIso_hom_inv _ _
    rw [h₀,h₁]
    exact hv a b hab
  · intro a
    apply structureIso_injective (closedStructureCechPairIso K c i hi (some a) none)
    rw [closedStructureCech_d0_read]
    have h₀ : (closedStructureCechChartIso K c i hi (some a)).hom.hom (p (some a)) = v.v a :=
      structureIso_hom_inv _ _
    have h₁ : (closedStructureCechChartIso K c i hi none).hom.hom (p none) = v.sixth :=
      structureIso_hom_inv _ _
    rw [h₀,h₁]
    exact hs a

#print axioms publishedClosedFibreStructureSectionsCechH1_zero
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
