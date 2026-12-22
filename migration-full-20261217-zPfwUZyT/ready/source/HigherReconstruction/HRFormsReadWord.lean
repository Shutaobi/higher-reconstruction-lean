import HigherReconstruction.HRFormsPacking
import HigherReconstruction.OddRoofDRFormsPositive

/-! Read the canonical Taylor lift and then reduce by its actual layer
quotient. Neither the ambient extension of the projection nor an unspecified
action of the morphism on Ωₙ appears in the read formula. -/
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

/-- One nonempty word, before division by its factorial. -/
def readWord (m f : ℕ) {a : ℕ} (z : Fin (a+1) → ZeroSeed k I W n) :
    (hochOps P W).ZL m n f :=
  if h : (∑ i, (z i).a) = f then
    let t := fun _ : Fin (a+1) => (0:ℤ)
    let p := fun i => t i - ((z i).a:ℤ)
    let y := positiveRead T p hs (Nat.succ_pos a) (fun i => (z i).v)
    moveOutput P W m n (gradeZero f a)
      (moveOutput P W m n (tuple_sum t (fun i => (z i).a) h)
        (HRForms.atom p (fun i => ((z i).a:ℤ))
          ((layer P .even (W:ℤ) ((∑ i,p i)+1) m).mkQ y) (fun i => (z i).ω.val)))
  else 0

theorem read_word (m f : ℕ) {a : ℕ} (z : Fin (a+1) → ZeroSeed k I W n) :
    pack T m (List.ofFn z) f = readWord T hs m f z := by
  rw [← atom_pack T m f a z]
  let t := fun _ : Fin (a+1) => (0:ℤ)
  by_cases h : (∑ i, (z i).a) = f
  · have he := cut_at_pure T t (Nat.succ_pos a) m (fun i => (z i).a) h
      (fun i => (z i).v) (fun i => (z i).ω)
    rw [outCut_read T _ hs (Nat.succ_pos a)] at he
    rw [readWord,dif_pos h]
    exact congrArg (moveOutput P W m n (gradeZero f a)) he
  · rw [readWord,dif_neg h,cut_wrong T t (Nat.succ_pos a) z m h,map_zero]

variable (u : Fin j → ZeroSeed k I W n)

def readRow (m f : ℕ) : ℕ → (hochOps P W).ZL m n f
  | 0 => 0
  | a+1 => ∑ z : Fin (a+1) → Fin j, readWord T hs m f (u ∘ z)

theorem read_row (x : (polyOps k o W).Zero n) (hu : Matches o x m n u)
    (hf : f≤n) (r : ℕ) :
    coeff o T x m r f = readRow T hs u m f r := by
  cases r with
  | zero => rfl
  | succ a =>
    rw [coeff_split o x T u hu hf,readRow]
    exact Finset.sum_congr rfl fun z _ => read_word T hs m f (u ∘ z)

#print axioms readWord
#print axioms read_word
#print axioms read_row
end Pieces
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
