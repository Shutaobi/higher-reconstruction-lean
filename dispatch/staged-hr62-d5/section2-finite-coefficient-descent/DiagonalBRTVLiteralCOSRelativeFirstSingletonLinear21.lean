import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeNormalBlockRing21
import HigherReconstruction.LQProof

/-! The ordinary singleton lift on the exact source of the original
composable first map. It retains the ordered Hom labels and the
chosen unit at each slot. It neither equips the quotient with a
differential nor identifies it with an abstract enveloping category. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open Characteristic.Unfold
open FiniteTw
open scoped Classical

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

def relativeCOSFirstValue21 (a : S.labels.Label) :
    RelativeNormalBlockAlgebra21 S K :=
  relativeNormalBlockMk21 S K
    (bareCobOneBlock21 K [relativeRawLabelEquiv21 S a])

def relativeCOSSourceAtom21 (i j : Slot.{0}) (n : ℤ)
    (a : HomLabel S.matrixIncidence i j) (ha : S.labels.degree a.val = n-1) :
    (zeroCode K (Composable.labels S.matrixIncidence S.labels.degree i j)).X n :=
  ⟨Finsupp.single a 1, Finsupp.single_mem_supported K _ ha⟩

def relativeCOSFirstSingleton21 (i j : Slot.{0}) (n : ℤ) :
    (zeroCode K (Composable.labels S.matrixIncidence S.labels.degree i j)).X n →ₗ[K]
      RelativeNormalBlockAlgebra21 S K :=
  (Finsupp.linearCombination K
    (fun a : HomLabel S.matrixIncidence i j => relativeCOSFirstValue21 S K a.val)).comp
      (Fiber K (Composable.labels S.matrixIncidence S.labels.degree i j) (n-1)).subtype

theorem relativeCOSFirstSingleton_applyAtom21 (i j : Slot.{0}) (n : ℤ)
    (a : HomLabel S.matrixIncidence i j) (ha : S.labels.degree a.val = n-1) :
    relativeCOSFirstSingleton21 S K i j n (relativeCOSSourceAtom21 S K i j n a ha) =
      relativeCOSFirstValue21 S K a.val := by
  change Finsupp.linearCombination K
    (fun b : HomLabel S.matrixIncidence i j => relativeCOSFirstValue21 S K b.val)
      (Finsupp.single a 1) = _
  simp only [Finsupp.linearCombination_single, one_smul]

theorem relativeCOSFirstSingleton_place21 (i j : Slot.{0}) (n : ℤ)
    (a : S.rankIdx i j n) :
    relativeCOSFirstSingleton21 S K i j n
      (relativeCOSSourceAtom21 S K i j n ⟨S.place i j n a,rfl,rfl⟩ rfl) =
        relativeNormalBlockMk21 S K (bareCobOneBlock21 K [relativeRawLetter21 S i j n a]) :=
  relativeCOSFirstSingleton_applyAtom21 S K i j n ⟨S.place i j n a,rfl,rfl⟩ rfl

theorem relativeCOSFirstSingleton_unit21 {m : Ops K S.labels.Label}
    (W : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m) (i : Slot.{0}) :
    relativeCOSFirstSingleton21 S K i i 0
      (unitCell (k:=K) (Composable.labels S.matrixIncidence S.labels.degree i i)
        (W.corner_unit i) (W.corner_unit_degree i)) =
          relativeNormalBlockMk21 S K (bareCobOneBlock21 K [relativeRawUnitLetter21 S i]) := by
  have h : S.labels.degree (W.corner_unit i).val = (0 : ℤ)-1 := by
    simpa only [zero_sub] using W.corner_unit_degree i
  exact relativeCOSFirstSingleton_applyAtom21 S K i i 0 (W.corner_unit i) h

#print axioms relativeCOSSourceAtom21
#print axioms relativeCOSFirstSingleton21
#print axioms relativeCOSFirstSingleton_applyAtom21
#print axioms relativeCOSFirstSingleton_place21
#print axioms relativeCOSFirstSingleton_unit21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
