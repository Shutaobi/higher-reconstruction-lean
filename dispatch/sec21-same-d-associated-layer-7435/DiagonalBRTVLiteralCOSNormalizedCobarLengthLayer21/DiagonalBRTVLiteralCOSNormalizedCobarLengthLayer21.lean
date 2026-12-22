import Mathlib.LinearAlgebra.Quotient.Basic
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarLengthPreserved21

/-! The positive length layer of the original clean cobar is
F_(n+1) modulo the pullback of F_n under its own inclusion.
The induced map is the same normalized differential. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarVariation BarCoderivation BarMarked
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J) {m : Ops k (Sigma J)}

def normalizedCobLengthBelowInSucc21 (k : Type) [Field k] (u : Sigma J) (n : ℕ) :
    Submodule k (normalizedCobLengthAtMost21 k u (n+1)) :=
  (normalizedCobLengthAtMost21 k u n).comap (normalizedCobLengthAtMost21 k u (n+1)).subtype

abbrev normalizedCobLengthLayer21 (k : Type) [Field k] (u : Sigma J) (n : ℕ) :=
  normalizedCobLengthAtMost21 k u (n+1) ⧸ normalizedCobLengthBelowInSucc21 k u n

abbrev normalizedCobLengthLayerMk21 (k : Type) [Field k] (u : Sigma J) (n : ℕ) :
    normalizedCobLengthAtMost21 k u (n+1) →ₗ[k] normalizedCobLengthLayer21 k u n :=
  (normalizedCobLengthBelowInSucc21 k u n).mkQ

theorem normalizedCobLengthLayer_mk_eq_zero21 (n : ℕ) (x : normalizedCobLengthAtMost21 k u (n+1)) :
    normalizedCobLengthLayerMk21 k u n x = 0 ↔ x.val ∈ normalizedCobLengthAtMost21 k u n :=
  Submodule.Quotient.mk_eq_zero (normalizedCobLengthBelowInSucc21 k u n)

theorem normalizedCobLengthLayer_eq_of_sub_mem21 (n : ℕ) (x y : normalizedCobLengthAtMost21 k u (n+1))
    (h : x.val-y.val ∈ normalizedCobLengthAtMost21 k u n) :
    normalizedCobLengthLayerMk21 k u n x = normalizedCobLengthLayerMk21 k u n y := by
  have hz := (normalizedCobLengthLayer_mk_eq_zero21 u n (x-y)).mpr h
  rw [map_sub] at hz
  exact sub_eq_zero.mp hz

def normalizedCobLengthDOn21 (st : StrictMinimal (susp J) u m) (n : ℕ) :
    normalizedCobLengthAtMost21 k u n →ₗ[k] normalizedCobLengthAtMost21 k u n :=
  ((normalizedCobDifferential21 u st).comp (normalizedCobLengthAtMost21 k u n).subtype).codRestrict
    (normalizedCobLengthAtMost21 k u n)
    (fun x => normalizedCobLengthAtMost_d_stable21 u st n x.property)

theorem normalizedCobLengthDOn_read21 (st : StrictMinimal (susp J) u m) (n : ℕ)
    (x : normalizedCobLengthAtMost21 k u n) :
    (normalizedCobLengthDOn21 u st n x).val = normalizedCobDifferential21 u st x.val := rfl

def normalizedCobLengthLayerD21 (st : StrictMinimal (susp J) u m) (n : ℕ) :
    normalizedCobLengthLayer21 k u n →ₗ[k] normalizedCobLengthLayer21 k u n :=
  (normalizedCobLengthBelowInSucc21 k u n).liftQ
    ((normalizedCobLengthLayerMk21 k u n).comp (normalizedCobLengthDOn21 u st (n+1))) (by
      intro x hx
      apply LinearMap.mem_ker.mpr
      change normalizedCobLengthLayerMk21 k u n (normalizedCobLengthDOn21 u st (n+1) x) = 0
      apply (normalizedCobLengthLayer_mk_eq_zero21 u n _).mpr
      change normalizedCobDifferential21 u st x.val ∈ normalizedCobLengthAtMost21 k u n
      exact normalizedCobLengthAtMost_d_stable21 u st n
        (show x.val ∈ normalizedCobLengthAtMost21 k u n from hx))

theorem normalizedCobLengthLayerD_mk21 (st : StrictMinimal (susp J) u m) (n : ℕ)
    (x : normalizedCobLengthAtMost21 k u (n+1)) :
    normalizedCobLengthLayerD21 u st n (normalizedCobLengthLayerMk21 k u n x) =
      normalizedCobLengthLayerMk21 k u n (normalizedCobLengthDOn21 u st (n+1) x) := rfl

#print axioms normalizedCobLengthLayer_mk_eq_zero21
#print axioms normalizedCobLengthLayer_eq_of_sub_mem21
#print axioms normalizedCobLengthDOn_read21
#print axioms normalizedCobLengthLayerD_mk21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
