import HigherReconstruction.JTFormula

/-!
# Agreement of the two actual differentials on arbitrary completed words

The universal comparison already gives agreement on ordinary tensors.
Both differentials are continuous for the stated topologies. Density,
not any algebraic generation claim, gives the full comparison.
-/
noncomputable section
namespace HigherReconstruction.PCDual.Joint
open HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open HigherReconstruction.PCTensor.Words
open HigherReconstruction.CompletedBarUnitInsertion
open HigherReconstruction.CompletedBarUnitLimit
open HigherReconstruction.CompletedBarAdicTower
open HigherReconstruction.CompletedBarAdicProducts
open HigherReconstruction.PCTensor.Bar
open HigherReconstruction.PCTensor.Faces
open scoped TensorProduct Classical
universe u
variable {k R Λ : Type u} [Field k] [CommRing R] [Algebra k R]
  [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
  {X : HigherReconstruction.HAdjoin.Data k Λ} {I : Ideal R} {S : Ordinary.PC k}

namespace Coeff
variable (c : Coeff I X S)
local notation "T" => Term k R (N R X)
local notation "B" => Two k R (N R X) (M R X)
local notation "W" => Append.Term Λ B
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 200000

variable [IsAdicComplete I Λ] (hc : Function.Bijective (scalar R X))
local notation "F" => Finished R X I
local notation "ψ" => wordMap R X hc I

theorem differential_ordinary (n : ℕ) (z : Weight X (n+1)) :
    c.pack hc n (completedD R X I n ((ψ).f (n+1) z)) =
      S.adjoin.gr.d (c.pack hc (n+1) ((ψ).f (n+1) z)) := by
  rw [← (ψ).comm,← c.square,← c.square]
  exact c.eval_comm z.val

theorem faces_ordinary (n : ℕ) (x : W (n+1)) :
    c.chart hc n (completedD R X I n ((Words.map R X I).f (n+1) x)) =
    S.data.pointed.cuts.faces.δ n (c.chart hc (n+1) ((Words.map R X I).f (n+1) x)) := by
  have hd := c.differential_ordinary hc n (normal R X hc (n+1) x)
  rw [wordMap_normal] at hd
  apply Single.injective S.data.pointed S.unit c.all_zero n
  exact hd.trans (Single.d_succ S.data.pointed S.unit c.all_zero n
    (c.chart hc (n+1) ((Words.map R X I).f (n+1) x)))

theorem faces (n : ℕ) (x : F (n+1)) :
    c.chart hc n (completedD R X I n x) =
      S.data.pointed.cuts.faces.δ n (c.chart hc (n+1) x) := by
  refine c.determine hc (n+1) (fun y => c.chart hc n (completedD R X I n y))
    (fun y => S.data.pointed.cuts.faces.δ n (c.chart hc (n+1) y))
    ?_ ?_ (c.faces_ordinary hc n) x
  · exact @Continuous.comp _ _ _ (topology R X I (n+1)) (topology R X I n)
      (weak k (S.data.first.word n).V) _ _ (c.chart_cont hc n) (d_continuous R X I n)
  · exact @Continuous.comp _ _ _ (topology R X I (n+1)) (weak k (S.data.first.word (n+1)).V)
      (weak k (S.data.first.word n).V) _ _ (S.data.pointed.cuts.faces_continuous n)
      (c.chart_cont hc (n+1))

theorem differential (n : ℕ) (x : F (n+1)) :
    c.pack hc n (completedD R X I n x) = S.adjoin.gr.d (c.pack hc (n+1) x) := by
  change Single.embed S.data.pointed S.unit c.all_zero n (c.chart hc n _) = _
  rw [c.faces]
  exact (Single.d_succ S.data.pointed S.unit c.all_zero n (c.chart hc _ x)).symm

#print axioms differential_ordinary
#print axioms faces
#print axioms differential
end Coeff
end HigherReconstruction.PCDual.Joint
