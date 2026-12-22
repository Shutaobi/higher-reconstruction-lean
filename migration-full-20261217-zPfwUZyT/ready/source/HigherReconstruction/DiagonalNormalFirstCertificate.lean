import HigherReconstruction.DiagonalNormalReadAtoms
/-! Graded normalized bar resolution of the ordinary diagonal.
All outer tensors are unrotated; k-linear maps are not required to be continuous. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open scoped TensorProduct
open Finset HigherReconstruction.ContactFormal.OddLaurent
    HigherReconstruction.ContactFormal.BarAdjacent
variable {k A : Type} [Field k] [Ring A] [Algebra k A] {n : ℕ}
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 125000

namespace Graded
variable {P : Pieces k A} {X Y Z W : Type}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z] [AddCommGroup W] [Module k W]
    {d e p r t : ℤ}

open HigherReconstruction.ContactFormal.HKR
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
variable {I : Type} [Fintype I] [DecidableEq I] [CharZero k]

open Small HigherReconstruction.DiagonalTower
namespace Cut
variable {α : ℤ} {s : Set ℤ}

open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal

open HigherReconstruction.ContactFormal.Series (Poly)
open HigherReconstruction.OddRoof.DiscChart.Weight (Labels)
open HigherReconstruction.OddRoof.DiscChart.Weight.CellLink (cutEquiv)
variable (B : Palette k I) (z : Labels I) (W : ℕ) (U : ℤ → Poly k I → Arrays B)

open HigherReconstruction.OddRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof.DiscChart.Weight.CellLink (cut_scalar scalarIn)
variable {M : ℕ} (hM : 3 < M) (f : MvPowerSeries I k)
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
open CF.Array

open Weight.CellLink (joint joint_eq basisKey component orient key vector)

/-- The finite-word normalization required of an external first map.
The empty word is present (n=0), and m.count none may be one. -/
structure AtomCertificate : Prop where
  read : ∀ (p : ℤ) {n : ℕ} (m : Cell I n) (b : ℤ × Finset I),
    Weight.deg (key m b).s (key m b).r = p → 1 ≤ Weight.wt W (key m b) →
    ∀ w : Fin n → B.S × ℤ, U p (keyAtom (key m b) 1) (List.ofFn w) =
      Weight.χ k (reorderEuler z (key m b)) • eulerTerm B z m b w
  other : ∀ (p : ℤ) {N : ℕ} (l : Cell I N) (b : ℤ × Finset I),
      Weight.deg (key l b).s (key l b).r = p → 1 ≤ Weight.wt W (key l b) →
      ∀ {n : ℕ}, n ≠ N → ∀ w : Fin n → B.S × ℤ, U p (keyAtom (key l b) 1) (List.ofFn w) = 0

variable (hW : 1 < W)
    (linear : ∀ p : ℤ, ∃ F : Poly k I →ₗ[k] Arrays B, ∀ x ∈ Weight.space k I W p 1,
      F x = U p x)
    (filtered : ∀ {r p : ℤ} {x : Poly k I}, 1 ≤ r → x ∈ Weight.space k I W p r →
      U p x ∈ tail B .even W r p)
    (C : AtomCertificate B z W U)
include hW linear filtered C

theorem same_first (d : ℤ) (x : Weight.space k I W (d-1) 1) :
    U (d-1) x.val = firstPiece B z W 1 d x := by
  have add (p : ℤ) (x y : Poly k I) (hx : x ∈ Weight.space k I W p 1)
      (hy : y ∈ Weight.space k I W p 1) : U p (x+y) = U p x + U p y := by
    obtain ⟨F,hF⟩ := linear p
    rw [← hF x hx,← hF y hy,← hF (x+y) (Submodule.add_mem _ hx hy),map_add]
  have scale (p : ℤ) (t : k) (x : Poly k I) (hx : x ∈ Weight.space k I W p 1) :
      U p (t • x) = t • U p x := by
    obtain ⟨F,hF⟩ := linear p
    rw [← hF x hx,← hF (t • x) (Submodule.smul_mem _ t hx),map_smul]
  exact (actual_first_atoms B z W U hW add filtered
    (atom_identity_one B z W U scale C.read C.other) (d-1) x.val x.property).trans
      (actualFirst_at B z W le_rfl x)

theorem tail_certificate : TailQuasi B W U :=
  actual_tailQuasi_one B z W U (same_first B z W U hW linear filtered C)

theorem scalar_certificate (h : 3 < W) :
    U 1 (scalarIn h f hf).val =
      HigherReconstruction.Characteristic.Unfold.lift false B.g B.g 1 (CF.firstRow B f) :=
  (same_first B z W U hW linear filtered C 2 (scalarIn h f hf)).trans
    (first_scalar B z h f hf)

#print axioms same_first
#print axioms tail_certificate
#print axioms scalar_certificate

end Cut
end Graded
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
