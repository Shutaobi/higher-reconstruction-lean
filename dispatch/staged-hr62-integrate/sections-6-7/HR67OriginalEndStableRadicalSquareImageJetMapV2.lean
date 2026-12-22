import HigherReconstruction.HR67OriginalEndStableCornerJetRepresentative
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The map of the actual End radical-square jet to the actual stable
quotient by the image of that same ideal. The square commutes with
the original Corner.read on its literal source representatives.
No comparison with the stable ring's own Jacobson radical is used. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open PCDual.GZ.AdicRadical
open scoped Classical
variable (k R M : Type) [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]

local notation "Λ" => Module.End R (R × M)
local notation "Q" => OriginalEndRadicalSquareJet R M
local notation "J₂" => ((radical Λ)^2)
local notation "A₀" => ((Standard.C R M).A k)
local notation "q₀" => ((Standard.C R M).read k)
local notation "q₂" => (Ideal.Quotient.mkₐ k J₂)

def originalStableImageRadicalSquare : Ideal A₀ :=
  Ideal.map (q₀).toRingHom J₂

local notation "I₀" => (originalStableImageRadicalSquare k R M)

instance originalStableImageRadicalSquare_twoSided : (I₀).IsTwoSided := by
  letI : RingHomSurjective (q₀).toRingHom := ⟨((Standard.C R M).laws k).onto⟩
  unfold originalStableImageRadicalSquare
  infer_instance

def originalStableRadicalSquareImageJetMap : Q →ₐ[k] A₀ ⧸ I₀ :=
  Ideal.quotientMapₐ I₀ q₀ (by
    intro x hx
    change q₀ x ∈ Ideal.map (q₀).toRingHom J₂
    exact Ideal.mem_map_of_mem (q₀).toRingHom hx)

theorem originalStableRadicalSquareImageJetMap_mk (x : Λ) :
    originalStableRadicalSquareImageJetMap k R M (q₂ x) =
      Ideal.Quotient.mkₐ k I₀ (q₀ x) := rfl

/-- The actual two quotient maps agree on the original Λ, using the
same Corner.read, not an independently chosen stable presentation. -/
theorem originalStableRadicalSquareImageJetMap_comp_mk :
    (originalStableRadicalSquareImageJetMap k R M).comp q₂ =
      (Ideal.Quotient.mkₐ k I₀).comp q₀ :=
  AlgHom.ext (originalStableRadicalSquareImageJetMap_mk k R M)

theorem originalStableRadicalSquareImageJetMap_surjective :
    Function.Surjective (originalStableRadicalSquareImageJetMap k R M) := by
  intro z
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mkₐ_surjective k I₀ z
  obtain ⟨x,rfl⟩ := ((Standard.C R M).laws k).onto y
  exact ⟨q₂ x,originalStableRadicalSquareImageJetMap_mk k R M x⟩

variable [IsLocalRing R] {a : M ≃ₗ[R] ∀ _ : Unit, M}

/-- On every element of the literal domain jet the kernel is exactly
vanishing of the surviving corner. -/
theorem originalStableRadicalSquareImageJetMap_zero_iff
    (D : EndAugmented (k:=k) (V:=Unit) (N:=fun _ : Unit => M) a) (z : Q) :
    originalStableRadicalSquareImageJetMap k R M z = 0 ↔
      (1 - q₂ (Standard.C R M).e : Q) * z * (1 - q₂ (Standard.C R M).e : Q) = 0 := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mkₐ_surjective k J₂ z
  rw [originalStableRadicalSquareImageJetMap_mk]
  have hzero : Ideal.Quotient.mkₐ k I₀ (q₀ x) = 0 ↔ q₀ x ∈ I₀ :=
    Ideal.Quotient.eq_zero_iff_mem
  have himage : q₀ x ∈ I₀ ↔ ∃ y : Λ, y ∈ J₂ ∧ q₀ y = q₀ x := by
    change q₀ x ∈ Ideal.map (q₀).toRingHom J₂ ↔ _
    exact Ideal.mem_map_iff_of_surjective (q₀).toRingHom ((Standard.C R M).laws k).onto
  exact hzero.trans (himage.trans
    (originalEndRadicalSquare_survivingCorner_zero_iff_sameStableImage D x).symm)

#print axioms originalStableRadicalSquareImageJetMap
#print axioms originalStableRadicalSquareImageJetMap_comp_mk
#print axioms originalStableRadicalSquareImageJetMap_surjective
#print axioms originalStableRadicalSquareImageJetMap_zero_iff
end HigherReconstruction.FiniteQuotient.Recognition
end
