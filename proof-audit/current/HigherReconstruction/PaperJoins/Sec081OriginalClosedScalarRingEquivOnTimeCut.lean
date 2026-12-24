import HigherReconstruction.D5GeoCechMarkedSpecialize
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Ideal.Operations

/-! A genuine onto marked t-specialization induces a canonical isomorphism
of the two closed scalar fibres. This works for noncommutative End algebras:
the fibres are A/m_R A and B/m_S B, NOT simply End(k ⊗ ΓT). -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
open IsLocalRing
universe u
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {R S A B : Type u} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
  [Ring A] [Algebra R A] [Ring B] [Algebra S B]

private theorem mapsClosedScalarSubmodule81 {L : Type u} [CommRing L] [IsLocalRing L]
    {M N : Type u} [AddCommGroup M] [Module L M] [AddCommGroup N] [Module L N]
    (u : M →ₗ[L] N) {x : M} (hx : x ∈ maximalIdeal L • (⊤ : Submodule L M)) :
    u x ∈ maximalIdeal L • (⊤ : Submodule L N) := by
  refine Submodule.smul_induction_on
    (p := fun z => u z ∈ maximalIdeal L • (⊤ : Submodule L N)) hx ?_ ?_
  · intro r hr z _
    rw [u.map_smul]
    exact Submodule.smul_mem_smul hr (show u z ∈ (⊤ : Submodule L N) from trivial)
  · intro x y hx hy
    rw [u.map_add]
    exact (maximalIdeal L • (⊤ : Submodule L N)).add_mem hx hy

def originalAlgebraClosedScalarIdeal81 (R A : Type u) [CommRing R] [IsLocalRing R] [Ring A] [Algebra R A] :
    Ideal A where
  carrier := ↑(maximalIdeal R • (⊤ : Submodule R A))
  zero_mem' := (maximalIdeal R • (⊤ : Submodule R A)).zero_mem
  add_mem' := (maximalIdeal R • (⊤ : Submodule R A)).add_mem
  smul_mem' a _ hx := mapsClosedScalarSubmodule81 (LinearMap.mulLeft R a) hx

instance originalAlgebraClosedScalarIdealTwoSided81 (R A : Type u)
    [CommRing R] [IsLocalRing R] [Ring A] [Algebra R A] :
    (originalAlgebraClosedScalarIdeal81 R A).IsTwoSided where
  mul_mem_of_left a hx := mapsClosedScalarSubmodule81 (LinearMap.mulRight R a) hx

variable (f : FibreMap R S) (ht : f.t ∈ maximalIdeal R)
variable (cut : MarkedSpecialization (Γ := A) (Δ := B) f)

include ht in
theorem originalMarkedTimeCut_closedScalar_iff81 (x : A) :
    cut.red x ∈ originalAlgebraClosedScalarIdeal81 S B ↔ x ∈ originalAlgebraClosedScalarIdeal81 R A := by
  let I := maximalIdeal R
  let J := maximalIdeal S
  have identical : Ideal.comap f.q J = I :=
    IsLocalRing.eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective f.q f.onto (K := maximalIdeal S))
  have rm (r : R) : f.q r ∈ J ↔ r ∈ I := by
    change r ∈ Ideal.comap f.q J ↔ r ∈ I
    rw [identical]
  have sm (r : R) (a : A) : cut.red (r • a) = f.q r • cut.red a := by
    rw [Algebra.smul_def, map_mul, cut.scalars, Algebra.smul_def]
  have lift {y : B} (hy : y ∈ J • (⊤ : Submodule S B)) :
      ∃ a : A, a ∈ I • (⊤ : Submodule R A) ∧ cut.red a = y := by
    refine Submodule.smul_induction_on
      (p := fun z => ∃ a : A, a ∈ I • (⊤ : Submodule R A) ∧ cut.red a = z) hy ?_ ?_
    · intro s hs b _
      obtain ⟨r, rfl⟩ := f.onto s
      obtain ⟨a, rfl⟩ := cut.onto b
      exact ⟨r • a, Submodule.smul_mem_smul ((rm r).1 hs) (show a ∈ (⊤ : Submodule R A) from trivial), sm r a⟩
    · rintro y z ⟨a,ha,ea⟩ ⟨b,hb,eb⟩
      exact ⟨a+b, (I • (⊤ : Submodule R A)).add_mem ha hb, (map_add cut.red a b).trans (congrArg₂ (·+·) ea eb)⟩
  constructor
  · intro hx
    obtain ⟨b,hb,eb⟩ := lift hx
    have m0 : cut.red (x-b) = 0 := (map_sub cut.red x b).trans (sub_eq_zero.mpr eb.symm)
    obtain ⟨z,hz⟩ := (cut.kernel (x-b)).1 m0
    have d : x-b ∈ I • (⊤ : Submodule R A) := hz ▸
      Submodule.smul_mem_smul ht (show z ∈ (⊤ : Submodule R A) from trivial)
    exact (sub_add_cancel x b) ▸ ((I • (⊤ : Submodule R A)).add_mem d hb)
  · intro hx
    change cut.red x ∈ J • (⊤ : Submodule S B)
    change x ∈ I • (⊤ : Submodule R A) at hx
    refine Submodule.smul_induction_on
      (p := fun z => cut.red z ∈ J • (⊤ : Submodule S B)) hx ?_ ?_
    · intro r hr a _
      rw [sm]
      exact Submodule.smul_mem_smul ((rm r).2 hr) (show cut.red a ∈ (⊤ : Submodule S B) from trivial)
    · intro a b ha hb
      rw [map_add]
      exact (J • (⊤ : Submodule S B)).add_mem ha hb

include f ht cut in
def originalClosedScalarRingMapOnTimeCut81 :
      (A ⧸ originalAlgebraClosedScalarIdeal81 R A) →+* (B ⧸ originalAlgebraClosedScalarIdeal81 S B) :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp cut.red) (fun x hx =>
    Ideal.Quotient.eq_zero_iff_mem.mpr ((originalMarkedTimeCut_closedScalar_iff81 f ht cut x).2 hx))

include f ht cut in
def originalClosedScalarRingEquivOnTimeCut81 :
      (A ⧸ originalAlgebraClosedScalarIdeal81 R A) ≃+* (B ⧸ originalAlgebraClosedScalarIdeal81 S B) := by
  let q := originalClosedScalarRingMapOnTimeCut81 f ht cut
  apply RingEquiv.ofBijective q
  constructor
  · apply (injective_iff_map_eq_zero q).2
    intro z hz
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
    change Ideal.Quotient.mk _ (cut.red a) = 0 at hz
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((originalMarkedTimeCut_closedScalar_iff81 f ht cut a).1
      (Ideal.Quotient.eq_zero_iff_mem.mp hz))
  · intro z
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨a,rfl⟩ := cut.onto b
    exact ⟨Ideal.Quotient.mk _ a,rfl⟩

theorem originalClosedScalarRingEquivOnTimeCut_reads81 (a : A) :
    originalClosedScalarRingEquivOnTimeCut81 f ht cut (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (cut.red a) := rfl

#print axioms originalClosedScalarRingEquivOnTimeCut81
#print axioms originalClosedScalarRingEquivOnTimeCut_reads81
end HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
end
