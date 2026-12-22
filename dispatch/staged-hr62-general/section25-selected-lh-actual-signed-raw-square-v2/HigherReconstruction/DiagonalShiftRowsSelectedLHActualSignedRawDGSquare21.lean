import HigherReconstruction.DiagonalShiftRowsSelectedLHNativeNegCompositionAssoc21
import HigherReconstruction.DiagonalShiftRowsSelectedLHNativeNegCompositionLeibniz21
import HigherReconstruction.DiagonalShiftRowsSelectedLHActualBinaryPerturbation21
import HigherReconstruction.DiagonalShiftRowsSelectedLHActualUnaryBarGrade21
import HigherReconstruction.HHBarCharSquare

/-! The original bar whose perturbation is actually used. Its labels and
degree are the original selected mixed raw labels. The existing bar-square
proof applies only after the actual native dg laws and exact signed Taylor
identification below. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open DiagonalTower DiagonalClasses DiagonalEnriched
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical TensorProduct

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T)

private theorem selectedLHMixedRawUnary_square21 (x : Letters k (Letter S)) :
    unary (raw S) (unary (raw S) x) = 0 := by
  have u : (unary (raw S)).comp (unary (raw S)) = 0 := by
    apply HHBarMap.ext_letter
    intro a
    rcases a with ⟨⟨i,j⟩,n,a⟩
    change unary (raw S) (unary (raw S) (Finsupp.single (pos S i j n a) 1)) = 0
    rw [← encode_atom, differential S i j n, differential S i j (n+1),
      (Ch S i j).dd, ← linear_apply, map_zero]
  exact LinearMap.congr_fun u x

/-- Exact RawDG witness for the original mixed cochain model. The temporary
minus on mul is the coordinate convention of its frozen bar constructor. -/
def selectedLHNativeSignedRawDG21 : Characteristic.RawDG k (g S) where
  d := unary (raw S)
  mul := selectedLHNegComposition21 S
  d_grade a b h := by
    have e : selectedLHUnaryDifferentialRows21 S [a] =
        -(unary (raw S) (Finsupp.single a 1)) := by
      change -(raw S [a]) = -(unary (raw S) (Finsupp.single a 1))
      exact (congrArg (fun x : Letters k (Letter S) => -x) (unary_single (raw S) a)).symm
    have hb : b ∈ (selectedLHUnaryDifferentialRows21 S [a]).support := by
      rw [e, Finsupp.support_neg]
      exact h
    simpa only [degree, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      using selectedLHUnaryDifferentialRows_grade21 S [a] b hb
  mul_grade a b c h := by
    rw [selectedLHNegComposition21, Rectifier.pair_single] at h
    rcases a with ⟨⟨i,j⟩,p,a⟩
    rcases b with ⟨⟨l,t⟩,q,b⟩
    by_cases e : l = j
    · subst l
      rw [selectedLHNegCompositionRows21, dif_pos rfl, Finsupp.support_neg] at h
      have r := (encode_typed S i t (p+q) (D.dg.m rfl (B S i j p a) (B S j t q b)) c h).2
      change g S c = (p-1) + (q-1) + 1
      omega
    · simp [selectedLHNegCompositionRows21, e] at h
  sq := selectedLHMixedRawUnary_square21 S
  assoc := selectedLHNegComposition_assoc21 S
  leibniz := selectedLHNegComposition_leibniz21 S

theorem selectedLHBarB1_add_binary21 :
    selectedLHBarB121 S + selectedLHBinaryPerturbation21 S = insertionBar (g S) (-(raw S)) := by
  rw [selectedLHBarB121, selectedLHBinaryPerturbation21, selectedLHRawRows_split21]
  apply HHBarMap.ext_word
  intro w
  let u := selectedLHUnaryDifferentialRows21 S
  let v := selectedLHBinaryPerturbationRows21 S
  have rows : (insertionSites w).map (insertAt (g S) (u + v)) =
      (insertionSites w).map (fun p => insertAt (g S) u p + insertAt (g S) v p) := by
    apply List.map_congr_left
    rintro ⟨l,m,r⟩ _
    change koszulSign k (degree (g S) l) • (word l * letter (u m + v m) * word r) =
      koszulSign k (degree (g S) l) • (word l * letter (u m) * word r) +
      koszulSign k (degree (g S) l) • (word l * letter (v m) * word r)
    rw [map_add, mul_add, add_mul, smul_add]
  simp only [LinearMap.add_apply, insertionBar_word]
  change ((insertionSites w).map (insertAt (g S) u)).sum +
      ((insertionSites w).map (insertAt (g S) v)).sum =
    ((insertionSites w).map (insertAt (g S) (u + v))).sum
  rw [rows, List.sum_map_add]

theorem selectedLHOriginalFullBar_square21 :
    (selectedLHBarB121 S + selectedLHBinaryPerturbation21 S).comp
      (selectedLHBarB121 S + selectedLHBinaryPerturbation21 S) = 0 := by
  rw [selectedLHBarB1_add_binary21,
    ← selectedLHConstructedRawDG_rows21 S (selectedLHNativeSignedRawDG21 S) rfl rfl]
  exact Characteristic.RawDG.square (selectedLHNativeSignedRawDG21 S)

#print axioms selectedLHNativeSignedRawDG21
#print axioms selectedLHBarB1_add_binary21
#print axioms selectedLHOriginalFullBar_square21
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
