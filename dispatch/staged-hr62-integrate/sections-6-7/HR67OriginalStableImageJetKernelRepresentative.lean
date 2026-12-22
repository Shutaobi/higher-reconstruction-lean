import HigherReconstruction.HR67OriginalEndStableRadicalSquareImageJetMap
import Mathlib.RingTheory.Ideal.Maps

/-! A class killed by the actual stable-jet map has a representative
in the kernel of the original free-idempotent quotient. Subtract
the actual radical-square witness, keeping the original jet fixed. -/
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
local notation "I₀" => (originalStableImageRadicalSquare k R M)
local notation "q₂" => (Ideal.Quotient.mkₐ k J₂)
local notation "θ₁" => (originalStableRadicalSquareImageJetMap k R M)

theorem originalStableRadicalSquareImageJetMap_mk_zero_has_radicalSquare_subtract
    (x : Λ) (h : θ₁ (q₂ x) = 0) :
    ∃ y : Λ, y ∈ J₂ ∧ q₀ (x - y) = 0 := by
  let q : Λ →+* A₀ := AlgHom.toRingHom q₀
  have hq : Function.Surjective q := ((Standard.C R M).laws k).onto
  have hzero : Ideal.Quotient.mk I₀ (q x) = 0 :=
    (originalStableRadicalSquareImageJetMap_mk k R M x).symm.trans h
  have hi : q x ∈ I₀ := Ideal.Quotient.eq_zero_iff_mem.mp hzero
  change q x ∈ Ideal.map q J₂ at hi
  obtain ⟨y, hy, hxy⟩ := (Ideal.mem_map_iff_of_surjective q hq).mp hi
  have hsub : q (x - y) = 0 := (map_sub q x y).trans (sub_eq_zero.mpr hxy.symm)
  exact ⟨y, hy, hsub⟩

theorem originalStableRadicalSquareImageJetMap_zero_iff_readKernelRepresentative (z : Q) :
    θ₁ z = 0 ↔ ∃ w : Λ, q₂ w = z ∧ q₀ w = 0 := by
  let j : Λ →ₐ[k] Q := q₂
  let T : Q →ₐ[k] (A₀ ⧸ I₀) := θ₁
  let r : A₀ →ₐ[k] (A₀ ⧸ I₀) := Ideal.Quotient.mkₐ k I₀
  change T z = 0 ↔ ∃ w : Λ, j w = z ∧ q₀ w = 0
  constructor
  · intro hz
    obtain ⟨x, hx⟩ := Ideal.Quotient.mkₐ_surjective k J₂ z
    have hx' : T (j x) = 0 := (congrArg T hx).trans hz
    obtain ⟨y, hy, hxy⟩ := originalStableRadicalSquareImageJetMap_mk_zero_has_radicalSquare_subtract
      k R M x hx'
    have hyj : j y = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hy
    have hw : j (x - y) = z :=
      (map_sub j x y).trans ((congrArg (fun v : Q => j x - v) hyj).trans
        ((sub_zero (j x)).trans hx))
    exact ⟨x - y, hw, hxy⟩
  · rintro ⟨w, hw, hwq⟩
    calc
      T z = T (j w) := congrArg T hw.symm
      _ = r (q₀ w) := originalStableRadicalSquareImageJetMap_mk k R M w
      _ = 0 := (congrArg r hwq).trans (map_zero r)

#print axioms originalStableRadicalSquareImageJetMap_mk_zero_has_radicalSquare_subtract
#print axioms originalStableRadicalSquareImageJetMap_zero_iff_readKernelRepresentative
end HigherReconstruction.FiniteQuotient.Recognition
