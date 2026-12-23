import HigherReconstruction.D5GeoSameCentralArc
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.Polynomial.Basic

/-! A single formal Cartan arc over K[s][[t]], not a collection of unrelated
marked points. The polynomial parameter acts only on the given (affine) arc
direction. The ring is complete in t, not the smaller ring K[[t]][s]. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl

open Singular GenericDoubleRoot
universe u
variable {K : Type u} [Field K]

private def tailAt81 {A : Type*} [CommRing A] (η : K →+* A) (T s : A)
    (a b d e f : ℤ) : A :=
  arcCore η T a + s*T^5*((arcCore η T b*arcCore η T d)*(arcCore η T e*arcCore η T f))

def cartanTailAt81 {A : Type*} [CommRing A] (η : K →+* A) (T s : A) : Vec A :=
  ![tailAt81 η T s 1 (-1) 2 3 4, tailAt81 η T s (-1) 1 2 3 4,
    tailAt81 η T s 2 1 (-1) 3 4, tailAt81 η T s 3 1 (-1) 2 4,
    tailAt81 η T s 4 1 (-1) 2 3]

def cartanAt81 {A : Type*} [CommRing A] (η : K →+* A) (T s : A) : Vec A :=
  fun i => T^2*cartanTailAt81 η T s i

theorem cartanAt_original81 {A : Type*} [CommRing A] (η : K →+* A) (T : A) (c : K) :
    cartanAt81 η T (η c) = cartanArc η T c := by
  funext i
  fin_cases i <;> rfl

theorem cartanAt_map81 {A B : Type*} [CommRing A] [CommRing B] (ρ : A →+* B)
    (η : K →+* A) (T s : A) (i : Index) :
    ρ (cartanAt81 η T s i) = cartanAt81 (ρ.comp η) (ρ T) (ρ s) i := by
  fin_cases i <;> simp [cartanAt81,cartanTailAt81,tailAt81,map_arcCore]

variable (K) in
abbrev FamilyDisk81 := PowerSeries (Polynomial K)

def familyConst81 : K →+* FamilyDisk81 K :=
  PowerSeries.C.comp Polynomial.C

def familyTime81 : FamilyDisk81 K := PowerSeries.X

def familyParameter81 : FamilyDisk81 K := PowerSeries.C Polynomial.X

def originalFamilyCartan81 : Vec (FamilyDisk81 K) :=
  cartanAt81 familyConst81 familyTime81 familyParameter81

def familyAt81 (c : K) : FamilyDisk81 K →+* Base K :=
  PowerSeries.map (Polynomial.evalRingHom c)

theorem specializeFamilyConst81 (c : K) :
    (familyAt81 c).comp familyConst81 = PowerSeries.C := by
  apply RingHom.ext
  intro x
  simp [RingHom.comp_apply,familyAt81,familyConst81]

theorem specializeOriginalCartan81 (c : K) (i : Index) :
    familyAt81 c (originalFamilyCartan81 i) = diskArc c i := by
  unfold originalFamilyCartan81
  rw [cartanAt_map81,specializeFamilyConst81]
  have ht : familyAt81 c (familyTime81 : FamilyDisk81 K) = PowerSeries.X := by
    simp [familyAt81,familyTime81]
  have hs : familyAt81 c (familyParameter81 : FamilyDisk81 K) = PowerSeries.C c := by
    simp [familyAt81,familyParameter81]
  simp only [ht,hs,cartanAt_original81,diskArc]

theorem familyCartanTailConstant81 (i : Index) :
    PowerSeries.constantCoeff
        (cartanTailAt81 (familyConst81 (K:=K)) familyTime81 familyParameter81 i) =
      Polynomial.C (α i : K) := by
  fin_cases i <;>
    simp [cartanTailAt81,tailAt81,familyConst81,familyTime81,familyParameter81,arcCore,α]

/-- Every nonzero signed difference has an invertible normalized factor over
the whole parameter ring, not just in each fibre. -/
theorem familySignedRootUnit81 (i j : Index) (ε : K)
    (hne : (α i : K) + ε*(α j : K) ≠ 0) :
    ∃ v : (FamilyDisk81 K)ˣ,
      originalFamilyCartan81 i + familyConst81 ε * originalFamilyCartan81 j =
        familyTime81^2 * (v : FamilyDisk81 K) := by
  let N : Index → FamilyDisk81 K := cartanTailAt81 familyConst81 familyTime81 familyParameter81
  have hv : IsUnit (N i + familyConst81 ε * N j) := by
    apply MvPowerSeries.isUnit_iff_constantCoeff.mpr
    change IsUnit (PowerSeries.constantCoeff (N i + familyConst81 ε * N j))
    rw [map_add, map_mul]
    have hi : PowerSeries.constantCoeff (N i) = Polynomial.C (α i : K) :=
      familyCartanTailConstant81 i
    have hj : PowerSeries.constantCoeff (N j) = Polynomial.C (α j : K) :=
      familyCartanTailConstant81 j
    have he : PowerSeries.constantCoeff (familyConst81 ε) = Polynomial.C ε := by
      simp only [familyConst81, RingHom.comp_apply, PowerSeries.constantCoeff_C]
    rw [hi, hj, he]
    simpa only [map_add,map_mul] using
      ((isUnit_iff_ne_zero.mpr hne).map (Polynomial.C : K →+* Polynomial K))
  obtain ⟨v,hv⟩ := hv
  refine ⟨v,?_⟩
  rw [hv]
  change _ * N i + _ * (_ * N j) = _ * (N i + _ * N j)
  ring

theorem universalHighestRootZero81 [CharZero K] :
    (originalFamilyCartan81 (K:=K) 1) = -(originalFamilyCartan81 (K:=K) 0) := by
  change familyTime81^2 * (arcCore (familyConst81 (K:=K)) familyTime81 (-1) +
    familyParameter81*familyTime81^5*((arcCore familyConst81 familyTime81 1 *
      arcCore familyConst81 familyTime81 2)*(arcCore familyConst81 familyTime81 3 *
      arcCore familyConst81 familyTime81 4))) = _
  change _ = -(familyTime81^2 * (arcCore (familyConst81 (K:=K)) familyTime81 1 +
    familyParameter81*familyTime81^5*((arcCore familyConst81 familyTime81 (-1) *
      arcCore familyConst81 familyTime81 2)*(arcCore familyConst81 familyTime81 3 *
      arcCore familyConst81 familyTime81 4))))
  simp only [arcCore_neg_one]
  ring

/-- The *same homomorphism* from the original marked Cartan coordinate ring
specializes to the earlier exact parameter, without a Weyl re-labelling. -/
def universalCartanParameter81 : Affine.Cartan K →+* FamilyDisk81 K :=
  MvPolynomial.eval₂Hom familyConst81 originalFamilyCartan81

theorem originalParameterIsSpecialization81 (c : K) :
    (familyAt81 c).comp universalCartanParameter81 = Affine.parameter c := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [universalCartanParameter81,familyAt81,familyConst81,Affine.parameter_C]
  · intro i
    simpa [universalCartanParameter81,Affine.parameter_X] using specializeOriginalCartan81 c i

#print axioms originalParameterIsSpecialization81
#print axioms specializeOriginalCartan81
#print axioms familySignedRootUnit81
#print axioms universalHighestRootZero81
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
end