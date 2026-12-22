import HigherReconstruction.HRFormsReadWord
import HigherReconstruction.HRFormsLayerEval

/-! At any cut the canonical lift itself computes every MC simplex.
One simultaneous finite alphabet suffices for the entire output. Its
choice is immaterial, and equality is tested in the actual completed
tensor model, not just at individual vertices or in cohomology. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 125000
set_option Elab.async false
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I] [CharZero k]
variable {P : Palette k I} {W n m j f : ℕ}
namespace Pieces
variable (o : Weight.Labels I) (T : Series P W) (hs : Swap T)

variable (u : Fin j → ZeroSeed k I W n)

def readTable (m : ℕ) : (hochOps P W).AtZero m n :=
  fun f => if f ≤ n then
    ∑ r ∈ Finset.range (m+1), Resum.divided k (readRow T hs u m f) r
  else 0

/-- This agreement is on every completed degree-zero input, not only
on simplices which happen to solve the curvature equation. -/
theorem read_complete (x : (polyOps k o W).Zero n) (hu : Matches o x m n u) :
    (hochOps P W).showCut (((hochOps P W).completed n (onForms o T x)).val m) =
      readTable T hs u m := by
  funext f
  by_cases hf : f ≤ n
  · rw [layer_at o T x m,layerFormula,layerCoeff_at,readTable,if_pos hf,
      Finset.sum_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact congrArg (fun y : (hochOps P W).ZL m n f => (r.factorial:k)⁻¹ • y)
      (read_row o T hs u x hu hf r)
  · rw [Ops.showCut,dif_neg (by omega),readTable,if_neg hf]

theorem read_same_cut (x y : (polyOps k o W).Zero n) (hu : Matches o x m n u)
    {j' : ℕ} (v : Fin j' → ZeroSeed k I W n) (hv : Matches o y m n v)
    (e : ((polyOps k o W).completed n x).val m = ((polyOps k o W).completed n y).val m) :
    readTable T hs u m = readTable T hs v m := by
  rw [← read_complete o T hs u x hu,← read_complete o T hs v y hv,
      layer_at o T x m,layer_at o T y m,e]

theorem read_mc (hc : Core T o) (x : (polyMC k o W).obj n)
    (hu : Matches o x.val m n u) :
    (hochOps P W).showCut
        (((hochOps P W).completed n ((mcMap o T hs hc).app n x).val).val m) =
      readTable T hs u m :=
  read_complete o T hs u x.val hu

theorem independent (hc : Core T o) (x : (polyMC k o W).obj n)
    (hu : Matches o x.val m n u) {j' : ℕ} (v : Fin j' → ZeroSeed k I W n)
    (hv : Matches o x.val m n v) :
    readTable T hs u m = readTable T hs v m :=
  (read_mc o T hs u hc x hu).symm.trans (read_mc o T hs v hc x hv)

/-- Simultaneous formula without choosing any splitting of a tensor map. -/
theorem read_present (hc : Core T o) (x : (polyMC k o W).obj n) (m : ℕ) :
    ∃ l : ℕ, ∃ v : Fin l → ZeroSeed k I W n,
      Matches o x.val m n v ∧
        (hochOps P W).showCut
          (((hochOps P W).completed n ((mcMap o T hs hc).app n x).val).val m) =
            readTable T hs v m := by
  obtain ⟨l,v,hv⟩ := alphabet o x.val m n
  exact ⟨l,v,hv,read_mc o T hs v hc x hv⟩

#print axioms read_complete
#print axioms read_same_cut
#print axioms read_mc
#print axioms independent
#print axioms read_present
end Pieces
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
