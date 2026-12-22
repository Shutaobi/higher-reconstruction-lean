import Mathlib.LinearAlgebra.Quotient.Basic
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarLengthPreserved21

/-! The positive length layer of the original clean cobar is
F_(n+1) modulo the pullback of F_n under its own inclusion.
The induced map is the same normalized differential. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarVariation BarCoderivation BarMarked

section NativeSubmoduleQuotient
variable {R A : Type} [Ring R] [AddCommGroup A] [Module R A]

private abbrev nativeLengthLayer21 (F : Submodule R A) (p : Submodule R F) : Type :=
  ↥F ⧸ p

private abbrev nativeLengthLayerMk21 (F : Submodule R A) (p : Submodule R F) :
    F →ₗ[R] nativeLengthLayer21 F p := p.mkQ

private theorem nativeLengthLayerMk_zero21 (F : Submodule R A) (p : Submodule R F)
    (x : F) : nativeLengthLayerMk21 F p x = 0 ↔ x ∈ p := by
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]

private def nativeLengthLayerMap21 (F : Submodule R A) (p : Submodule R F)
    (f : F →ₗ[R] F) (h : p ≤ p.comap f) :
    nativeLengthLayer21 F p →ₗ[R] nativeLengthLayer21 F p :=
  p.mapQ p f h

end NativeSubmoduleQuotient

variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J) {m : Ops k (Sigma J)}

def normalizedCobLengthBelowInSucc21 (k : Type) [Field k] (u : Sigma J) (n : ℕ) :
    Submodule k (normalizedCobLengthAtMost21 k u (n+1)) :=
  (normalizedCobLengthAtMost21 k u n).comap (normalizedCobLengthAtMost21 k u (n+1)).subtype

abbrev normalizedCobLengthLayer21 (k : Type) [Field k] (u : Sigma J) (n : ℕ) : Type :=
  nativeLengthLayer21 (R:=k) (A:=NormalizedBlockAlgebra21 k u)
    (normalizedCobLengthAtMost21 k u (n+1)) (normalizedCobLengthBelowInSucc21 k u n)

abbrev normalizedCobLengthLayerMk21 (k : Type) [Field k] (u : Sigma J) (n : ℕ) :
    normalizedCobLengthAtMost21 k u (n+1) →ₗ[k] normalizedCobLengthLayer21 k u n :=
  nativeLengthLayerMk21 (R:=k) (A:=NormalizedBlockAlgebra21 k u)
    (normalizedCobLengthAtMost21 k u (n+1)) (normalizedCobLengthBelowInSucc21 k u n)

theorem normalizedCobLengthLayer_mk_eq_zero21 (n : ℕ) (x : normalizedCobLengthAtMost21 k u (n+1)) :
    normalizedCobLengthLayerMk21 k u n x = 0 ↔ x.val ∈ normalizedCobLengthAtMost21 k u n :=
  nativeLengthLayerMk_zero21 (R:=k) (A:=NormalizedBlockAlgebra21 k u)
    (normalizedCobLengthAtMost21 k u (n+1)) (normalizedCobLengthBelowInSucc21 k u n) x

theorem normalizedCobLengthLayer_eq_of_sub_mem21 (n : ℕ) (x y : normalizedCobLengthAtMost21 k u (n+1))
    (h : x.val-y.val ∈ normalizedCobLengthAtMost21 k u n) :
    normalizedCobLengthLayerMk21 k u n x = normalizedCobLengthLayerMk21 k u n y := by
  let q : normalizedCobLengthAtMost21 k u (n+1) →ₗ[k] normalizedCobLengthLayer21 k u n :=
    normalizedCobLengthLayerMk21 k u n
  have hz : q (x-y) = 0 := (normalizedCobLengthLayer_mk_eq_zero21 u n (x-y)).mpr h
  have hmap : q (x-y) = q x-q y := map_sub q x y
  exact sub_eq_zero.mp (hmap.symm.trans hz)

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
  nativeLengthLayerMap21 (R:=k) (A:=NormalizedBlockAlgebra21 k u)
    (normalizedCobLengthAtMost21 k u (n+1)) (normalizedCobLengthBelowInSucc21 k u n)
    (normalizedCobLengthDOn21 u st (n+1)) (by
      intro x hx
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
