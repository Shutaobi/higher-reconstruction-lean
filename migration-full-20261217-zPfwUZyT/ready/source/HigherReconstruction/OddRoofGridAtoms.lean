import HigherReconstruction.OddRoofGridRun
/-! Running a finite table on actual monomial flags reads exactly
one ordered list of keys, or zero if any input is beyond the cutoff. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof

namespace PolyComparison.Flow
open Finset
open DiscChart
variable {P : Palette k I} {o : Weight.Labels I} {W : ℕ}

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open Weight (Key wt)
namespace Grid
open scoped Classical
variable {p q r s : ℤ} {x : LP k I} {u v : Word k I}
variable {js ks : List (Key I)} {j : Key I}


variable (hW : 1 < W) (m : ℕ) (R : Table P)

def Seen (W m : ℕ) (js : List (Key I)) : Prop :=
  ∀ j ∈ js, Weight.wt W j ≤ (m:ℤ)

theorem step_atom (j : Key I) (hj : 1 ≤ Weight.wt W j) (ks : List (Key I)) :
    step hW m P (atom k j) R ks = if Weight.wt W j ≤ (m:ℤ) then R (ks++[j]) else 0 := by
  change (∑ i ∈ keys I hW (deg j) m, Weight.entry i (Cut.keyAtom j (1:k)) • R (ks++[i])) = _
  by_cases h : Weight.wt W j ≤ (m:ℤ)
  · rw [if_pos h,sum_eq_single_of_mem j (mem_keys.mpr ⟨rfl,hj,h⟩)]
    · rw [Cut.entry_keyAtom,if_pos rfl,one_smul]
    intro i _ hi
    rw [Cut.entry_keyAtom,if_neg hi,zero_smul]
  rw [if_neg h]
  apply sum_eq_zero
  intro i hi
  have hn : i ≠ j := fun e => h (e ▸ (mem_keys.mp hi).2.2)
  rw [Cut.entry_keyAtom,if_neg hn,zero_smul]

theorem run_atoms (g : Good W js) (ks : List (Key I)) :
    run hW m P (letters k js) R ks =
      if Seen W m js then R (ks++js) else 0 := by
  induction js generalizing ks with
  | nil =>
    change R ks = _
    simp [Seen]
  | cons i js ih =>
    have gi := g _ List.mem_cons_self
    have gj : Good W js := fun j hj => g j (List.mem_cons_of_mem _ hj)
    change step hW m P (atom k i) (run hW m P (letters k js) R) ks = _
    rw [step_atom _ _ _ _ gi,ih gj]
    have e : Seen W m (i::js) ↔ Weight.wt W i ≤ (m:ℤ) ∧ Seen W m js := by simp [Seen]
    simp only [e,List.append_assoc,List.singleton_append]
    split <;> simp_all

theorem eval_atoms (g : Good W js) :
    eval hW m R (letters k js) = if Seen W m js then R js else 0 := by
  rw [eval,run_atoms hW m R g,List.nil_append]

#print axioms step_atom
#print axioms run_atoms
#print axioms eval_atoms
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
