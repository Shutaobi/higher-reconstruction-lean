import HigherReconstruction.PCBarView
import HigherReconstruction.PCWordTransfer
import HigherReconstruction.PCWordMultiply

/-!
# Jets separate completed words, and the differential descends

In weight zero this is the m-adic module Λ. In positive weights this
is the completed k-tensor of the left word with the final eΛ-factor.
-/
noncomputable section
namespace HigherReconstruction.PCTensor.Words
open HigherReconstruction.HAdjoin
open HigherReconstruction.CompletedBarUnitInsertion
open HigherReconstruction.CompletedBarUnitLimit
open HigherReconstruction.CompletedBarAdicTower
open HigherReconstruction.CompletedBarAdicProducts
open HigherReconstruction.CompletedBarBirthLimit
open HigherReconstruction.PCTensor.Bar
open HigherReconstruction.PCTensor.Faces
open HigherReconstruction.CompletedBarAugmentedCone
open HigherReconstruction.CompletedBarFlatComplex
open HigherReconstruction.CompletedBarFiniteAdic
open scoped TensorProduct
universe u
variable {k : Type u} [Field k] (R : Type u) {Λ : Type u}
  [CommRing R] [Algebra k R] [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
  (X : Data k Λ)

local notation "T" => Term k R (N R X)
local notation "B" => Two k R (N R X) (M R X)
local notation "W" => Append.Term Λ B

set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1800000

variable (I : Ideal R) [IsAdicComplete I Λ]
local notation "F" => Finished R X I

def view : ∀ n, View (W n) (F n) (fun j => Jet R X I j n)
  | 0 => moduleView k R Λ I
  | q+1 => tensorView k R (N R X) (M R X) I q

abbrev topology (n : ℕ) := (view R X I n).topology

theorem topology_zero : topology R X I 0 = (adicBasis I Λ).topology :=
  moduleView_top k R Λ I

theorem topology_succ (q : ℕ) :
    topology R X I (q+1) = fieldTop k R (N R X) (M R X) I q :=
  tensorView_top k R (N R X) (M R X) I q

theorem put_eq (n : ℕ) (x : W n) : (view R X I n).put x = (map R X I).f n x := by
  cases n <;> rfl

theorem out_eq (n j : ℕ) (x : W n) :
    (view R X I n).out j ((view R X I n).put x) = reduce R X I j n x := by
  cases n with
  | zero => rfl
  | succ q => exact completeTwo_eval k R (N R X) (M R X) I q j x

theorem out_add (n j : ℕ) (x y : F n) :
    (view R X I n).out j (x+y) = (view R X I n).out j x + (view R X I n).out j y := by
  cases n with
  | zero => exact map_add (moduleMk k R Λ I j) x y
  | succ q =>
    exact congrArg (fun z : TwoLimit k R (N R X) (M R X) I q => z.val j)
      (map_add (twoEquiv k R (N R X) (M R X) I q) x y)

theorem out_smul (n j : ℕ) (c : k) (x : F n) :
    (view R X I n).out j (c • x) = c • (view R X I n).out j x := by
  cases n with
  | zero => exact map_smul (moduleMk k R Λ I j) c x
  | succ q =>
    exact congrArg (fun z : TwoLimit k R (N R X) (M R X) I q => z.val j)
      (map_smul (twoEquiv k R (N R X) (M R X) I q) c x)

theorem out_d (n j : ℕ) {x y : F (n+1)}
    (h : (view R X I (n+1)).out j x = (view R X I (n+1)).out j y) :
    (view R X I n).out j (completedD R X I n x) =
    (view R X I n).out j (completedD R X I n y) := by
  cases n with
  | zero =>
    exact (Pairing.extended_jet k I (pairing R X) x j).trans
      ((congrArg (Pairing.reduced k I (pairing R X) j) h).trans
        (Pairing.extended_jet k I (pairing R X) y j).symm)
  | succ q =>
    let ev := fun w : TwoLimit k R (N R X) (M R X) I q => w.val j
    exact (congrArg ev (faces_chart k R (N R X) (M R X) I q x)).trans
      ((congrArg (finiteDiff k R (N R X) (M R X) I q j) h).trans
        (congrArg ev (faces_chart k R (N R X) (M R X) I q y)).symm)

theorem d_continuous (n : ℕ) :
    @Continuous _ _ (topology R X I (n+1)) (topology R X I n) (completedD R X I n) := by
  apply point_factor
  intro j
  let C := view R X I (n+1)
  refine ⟨j,fun v => (view R X I n).out j (completedD R X I n (C.put (C.choose j v))),?_⟩
  intro x
  exact out_d R X I n j (C.choose_spec j _).symm

#print axioms topology_zero
#print axioms topology_succ
#print axioms put_eq
#print axioms out_eq
#print axioms out_add
#print axioms out_smul
#print axioms out_d
#print axioms d_continuous
end HigherReconstruction.PCTensor.Words
