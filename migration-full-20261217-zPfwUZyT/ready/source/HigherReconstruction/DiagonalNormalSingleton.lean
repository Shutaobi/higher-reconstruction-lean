import HigherReconstruction.DiagonalNormalFirstCertificate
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

/-- The one-aerial-vertex row: independent of the filtration, and defined
also on keys of negative weights. It is computed using finite sums on
each word. The subsequent identities reduce it to a single signed star. -/
def singleton (j : Weight.Key I) : Arrays B :=
  List.ofFnRec (C:=fun _ => (B.S × ℤ) →₀ k)
    (fun _ w => firstSum B z (Weight.deg j.s j.r+1) (keyAtom j 1) w)

theorem singleton_at (j : Weight.Key I) (w : Fin n → B.S × ℤ) :
    singleton B z j (List.ofFn w) = firstSum B z (Weight.deg j.s j.r+1) (keyAtom j 1) w := by
  rw [singleton,List.ofFnRec_ofFn]

theorem singleton_read (m : Cell I n) (b : ℤ × Finset I) (w : Fin n → B.S × ℤ) :
    singleton B z (key m b) (List.ofFn w) =
      Weight.χ k (reorderEuler z (key m b)) • eulerTerm B z m b w := by
  rw [singleton_at,firstSum_single B z m b 1 (by omega),mul_one]

theorem singleton_other {N : ℕ} (l : Cell I N) (b : ℤ × Finset I)
    (ne : n ≠ N) (w : Fin n → B.S × ℤ) :
    singleton B z (key l b) (List.ofFn w) = 0 := by
  rw [singleton_at,firstSum_other B z l b 1 ne]

theorem singleton_eq (j : Weight.Key I) (h : 1 ≤ Weight.wt W j) :
    singleton B z j = actualFirst B z W (Weight.deg j.s j.r) (keyAtom j (1:k)) := by
  let p := Weight.deg j.s j.r
  let v : Weight.space k I W (p+1-1) 1 := ⟨_, keyAtom_mem W j (1:k) (by omega) h⟩
  funext u
  induction u using List.ofFnRec with
  | h n w =>
    have e := actualFirst_sum B z W (d:=p+1) le_rfl v w
    change actualFirst B z W (p+1-1) (keyAtom j 1) _ = firstSum B z (p+1) (keyAtom j 1) w at e
    rw [add_sub_cancel_right] at e
    exact (singleton_at B z j w).trans e.symm

theorem singleton_depth (j : Weight.Key I) :
    singleton B z j ∈ tail B .even W (Weight.wt W j) (Weight.deg j.s j.r) := by
  let p := Weight.deg j.s j.r
  let r := Weight.wt W j
  let v : Weight.space k I W (p+1-1) r := ⟨_, keyAtom_mem W j (1:k) (by omega) le_rfl⟩
  let g := signedIso B W r (p+1) ((tailFirst B W r).app (p+1) (cutEquiv z W r (p+1) v))
  have he : singleton B z j = g.val := by
    funext u
    induction u using List.ofFnRec with
    | h n w => exact (singleton_at B z j w).trans (firstPiece_sum B z W v w).symm
  have h : singleton B z j ∈ tail B .even W r (p+1-1) := he.symm ▸ g.property
  rw [add_sub_cancel_right] at h
  exact h

theorem singleton_tail (j : Weight.Key I) (_h : 1 ≤ Weight.wt W j) :
    singleton B z j ∈ tail B .even W (Weight.wt W j) (Weight.deg j.s j.r) :=
  singleton_depth B z W j

theorem singleton_closed (j : Weight.Key I) :
    dAt B .even (Weight.deg j.s j.r) (singleton B z j) = 0 := by
  let p := Weight.deg j.s j.r
  let r := Weight.wt 1 j
  let v : Weight.space k I 1 (p+1-1) r := ⟨_, keyAtom_mem 1 j (1:k) (by omega) le_rfl⟩
  let f := (tailFirst B 1 r).app (p+1) (cutEquiv z 1 r (p+1) v)
  have he : singleton B z j = (signedIso B 1 r (p+1) f).val := by
    funext u
    induction u using List.ofFnRec with
    | h n w => exact (singleton_at B z j w).trans (firstPiece_sum B z 1 v w).symm
  have h : dAt B .even (p+1-1) (singleton B z j) = 0 := by
    rw [he,←signedIso_diff]
    have hd : (tailTarget k I 1 r).d (p+1) f = 0 := by
      unfold f
      rw [(tailFirst B 1 r).comm]
      exact map_zero ((tailFirst B 1 r).app (p+1+1))
    rw [hd,map_zero]
    rfl
  rw [add_sub_cancel_right] at h
  exact h

#print axioms singleton_read
#print axioms singleton_other
#print axioms singleton_eq
#print axioms singleton_depth
#print axioms singleton_tail
#print axioms singleton_closed

end Cut
end Graded
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
