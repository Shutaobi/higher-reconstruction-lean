import HigherReconstruction.DiagonalNormalTailRows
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


open Weight.CellLink (joint joint_eq basisKey component orient key vector)

open scoped Classical
def keyAtom (j : Weight.Key I) (t : k) : Poly k I :=
  Weight.assemble (Weight.deg j.s j.r) (fun i => if i=j then t else 0)

omit [Fintype I] [CharZero k] [DecidableEq I] in
theorem entry_keyAtom (j : Weight.Key I) (t : k) (i : Weight.Key I) :
    Weight.entry i (keyAtom j t) = if i=j then t else 0 := by
  apply Weight.assemble_apply
  intro a ha
  by_cases e : a = j
  · rw [e]
  exact (ha (if_neg e)).elim

omit [Fintype I] [CharZero k] in
theorem keyAtom_mem (j : Weight.Key I) (t : k)
    (h : Weight.deg j.s j.r = p) (hw : r ≤ Weight.wt W j) :
    keyAtom j t ∈ Weight.space k I W p r := by
  intro i hi
  rw [entry_keyAtom]
  by_cases e : i = j
  · subst i
    exact (hi ⟨h,hw⟩).elim
  rw [if_neg e]

omit [CharZero k] in
theorem key_injective {m l : Cell I n} {b c : ℤ × Finset I} (h : key m b = key l c) :
    m=l ∧ b=c := by
  have eq : (⟨⟨n,m⟩,b⟩ : Weight.CellLink.Slot I) = ⟨⟨n,l⟩,c⟩ :=
    Weight.CellLink.decode_injective h
  exact ⟨eq_of_heq (Sigma.mk.inj (congrArg Prod.fst eq)).2,congrArg Prod.snd eq⟩

omit [CharZero k] [DecidableEq I] in
theorem key_total (m : Cell I n) (b : ℤ × Finset I)
    (h : Weight.deg (key m b).s (key m b).r = d-1) :
    basisKey (d+(m.count none:ℤ)) b.2 = b := by
  rw [Weight.CellLink.key_deg] at h
  apply Weight.CellLink.basisKey_unique
  omega

#print axioms entry_keyAtom
#print axioms keyAtom_mem
#print axioms key_injective
#print axioms key_total

end Cut
end Graded
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
