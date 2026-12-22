import HigherReconstruction.GZEndAugmented
import HigherReconstruction.GZEndRadicalPowers

/-! The actual degree-zero generator space of the original marked
augmentation, expressed as the kernel in Λ/J². This is the literal
first radical layer, not the unrelated m_R-adic first jet, and does
not construct a DG minimal model or a potential. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open Standard IsLocalRing PCDual.GZ.AdicRadical
open scoped Classical
universe u

abbrev OriginalEndRadicalSquareJet (R M : Type u) [CommRing R] [AddCommGroup M]
    [Module R M] :=
  let A := Module.End R (R × M)
  A ⧸ (radical A)^2

variable {k R M V : Type u} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
  [IsLocalRing R]
  {N : V → Type u} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
  {a : M ≃ₗ[R] ∀ i, N i}
  (D : EndAugmented (k:=k) a)

local notation "Λ" => Module.End R (R × M)
local notation "Q" => OriginalEndRadicalSquareJet R M
local notation "q₂" => Ideal.Quotient.mkₐ k ((radical Λ)^2)

namespace EndAugmented

def radicalSquareRead : Q →ₐ[k] (Option V → k) :=
  Ideal.Quotient.liftₐ ((radical Λ)^2) D.π (fun x hx => by
    have hin : (radical Λ)^2 ≤ radical Λ := by
      change (radical Λ) ^ Nat.succ 1 ≤ radical Λ
      rw [Submodule.pow_succ]
      apply Ideal.mul_le.mpr
      intro g _ z hz
      change g • z ∈ radical Λ
      exact Submodule.smul_mem (radical Λ) g hz
    have hz : x ∈ RingHom.ker D.π.toRingHom := by
      rw [D.kernel]
      exact hin hx
    exact hz)

def radicalSquareSection : (Option V → k) →ₐ[k] Q :=
  (q₂).comp D.i

theorem radicalSquareRead_mk (x : Λ) : D.radicalSquareRead (q₂ x) = D.π x := rfl

theorem radicalSquareRead_section : Function.LeftInverse D.radicalSquareRead D.radicalSquareSection :=
  D.section_law

theorem radicalSquareSection_vertex (i : Option V) :
    D.radicalSquareSection (Pi.single i 1) = q₂ (endMark a i) := by
  change q₂ (D.i (Pi.single i 1)) = q₂ (endMark a i)
  rw [D.vertex]

def originalArrowLayer : Submodule k Q := LinearMap.ker D.radicalSquareRead.toLinearMap

theorem originalArrowLayer_mk_iff (x : Λ) :
    q₂ x ∈ D.originalArrowLayer ↔ x ∈ radical Λ := by
  change x ∈ RingHom.ker D.π.toRingHom ↔ x ∈ radical Λ
  rw [D.kernel]

theorem originalArrowLayer_lift (y : Q) (hy : y ∈ D.originalArrowLayer) :
    ∃ x : Λ, x ∈ radical Λ ∧ q₂ x = y := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mkₐ_surjective k ((radical Λ)^2) y
  exact ⟨x,(D.originalArrowLayer_mk_iff x).mp hy,rfl⟩

theorem originalArrowLayer_mul_eq_zero {x y : Q}
    (hx : x ∈ D.originalArrowLayer) (hy : y ∈ D.originalArrowLayer) : x * y = 0 := by
  obtain ⟨u,hu,rfl⟩ := D.originalArrowLayer_lift x hx
  obtain ⟨v,hv,rfl⟩ := D.originalArrowLayer_lift y hy
  rw [← map_mul]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  change u * v ∈ (radical Λ) ^ Nat.succ 1
  rw [Submodule.pow_succ]
  have hu' : u ∈ (radical Λ) ^ Nat.succ 0 := by
    rw [Submodule.pow_succ, Submodule.pow_zero]
    have hone : (1 : Λ) ∈ (1 : Ideal Λ) := by simp [Ideal.one_eq_top]
    simpa only [one_mul] using (Ideal.mul_mem_mul hone hu)
  exact Ideal.mul_mem_mul hu' hv

theorem originalArrowLayer_finite [Module.Finite R M] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] [FiniteDimensional k (R ⧸ maximalIdeal R)] :
    FiniteDimensional k ↥D.originalArrowLayer := by
  letI : FiniteDimensional k Q := radical_jet_finite (k:=k) (R:=R) (A:=Λ) 2
  infer_instance

#print axioms radicalSquareRead_section
#print axioms radicalSquareSection_vertex
#print axioms originalArrowLayer_mk_iff
#print axioms originalArrowLayer_lift
#print axioms originalArrowLayer_mul_eq_zero
#print axioms originalArrowLayer_finite
end EndAugmented
end HigherReconstruction.FiniteQuotient.Recognition
end
