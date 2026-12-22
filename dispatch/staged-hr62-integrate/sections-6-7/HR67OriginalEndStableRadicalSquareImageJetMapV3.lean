import HigherReconstruction.HR67OriginalEndFirstArrowLayer
import HigherReconstruction.PeifferStable
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The actual map of the original End radical-square jet to the
actual stable quotient by the image of that same ideal. Read its
commuting square on the original End representatives, independently
of any identification of the kernel or the stable radical. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open PCDual.GZ.AdicRadical
open scoped Classical
variable (k R M : Type) [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]

local notation "Λ" => Module.End R (R × M)
local notation "Q" => OriginalEndRadicalSquareJet R M
local notation "J₂" => ((radical Λ)^2)
local notation "A₀" => (HigherReconstruction.FiniteQuotient.Corner.A (Standard.C R M) k)
local notation "q₀" => (HigherReconstruction.FiniteQuotient.Corner.read (Standard.C R M) k)
local notation "q₂" => (Ideal.Quotient.mkₐ k J₂)

def originalStableImageRadicalSquare : Ideal A₀ :=
  Ideal.map (AlgHom.toRingHom q₀) J₂

local notation "I₀" => (originalStableImageRadicalSquare k R M)

instance originalStableImageRadicalSquare_twoSided : Ideal.IsTwoSided I₀ := by
  letI : RingHomSurjective (AlgHom.toRingHom q₀) := ⟨((Standard.C R M).laws k).onto⟩
  unfold originalStableImageRadicalSquare
  infer_instance

def originalStableRadicalSquareImageJetMap : Q →ₐ[k] (A₀ ⧸ I₀) :=
  Ideal.quotientMapₐ I₀ q₀ (by
    intro x hx
    change q₀ x ∈ Ideal.map (AlgHom.toRingHom q₀) J₂
    exact Ideal.mem_map_of_mem (AlgHom.toRingHom q₀) hx)

theorem originalStableRadicalSquareImageJetMap_mk (x : Λ) :
    originalStableRadicalSquareImageJetMap k R M (q₂ x) =
      Ideal.Quotient.mkₐ k I₀ (q₀ x) := rfl

theorem originalStableRadicalSquareImageJetMap_comp_mk :
    (originalStableRadicalSquareImageJetMap k R M).comp q₂ =
      (Ideal.Quotient.mkₐ k I₀).comp q₀ := by
  apply AlgHom.ext
  intro x
  exact originalStableRadicalSquareImageJetMap_mk k R M x

theorem originalStableRadicalSquareImageJetMap_surjective :
    Function.Surjective (originalStableRadicalSquareImageJetMap k R M) := by
  let jA : A₀ →ₐ[k] (A₀ ⧸ I₀) := Ideal.Quotient.mkₐ k I₀
  intro z
  obtain ⟨y, hy⟩ := Ideal.Quotient.mkₐ_surjective k I₀ z
  obtain ⟨x, hx⟩ := ((Standard.C R M).laws k).onto y
  have hr : jA (q₀ x) = z := (congrArg jA hx).trans hy
  exact ⟨q₂ x, (originalStableRadicalSquareImageJetMap_mk k R M x).trans hr⟩

#print axioms originalStableImageRadicalSquare_twoSided
#print axioms originalStableRadicalSquareImageJetMap_mk
#print axioms originalStableRadicalSquareImageJetMap_comp_mk
#print axioms originalStableRadicalSquareImageJetMap_surjective
end HigherReconstruction.FiniteQuotient.Recognition
