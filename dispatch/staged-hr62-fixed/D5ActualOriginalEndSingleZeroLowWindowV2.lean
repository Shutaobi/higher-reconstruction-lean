import D5ActualMeetEndModuleSheaf
import D5ActualOriginalCechProductModuleMaps
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.Algebra.Homology.ShortComplex.Basic

/-! The degree (-1,0,1) window of the single actual End sheaf, and the
same window of its unaugmented ordered Čech coefficient sheaves. These
are ordinary short complexes of the original scheme's modules. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)

def nativeD5OriginalEndCechZeroModule : (literalSixChartScheme K).Modules :=
  Limits.terminal ((literalSixChartScheme K).Modules)

theorem nativeD5OriginalEndCechZeroModule_isZero :
    IsZero (nativeD5OriginalEndCechZeroModule K) :=
  (terminalIsTerminal (C := (literalSixChartScheme K).Modules)).isZero

def nativeD5OriginalEndSingleZeroLowWindow :
    ShortComplex ((literalSixChartScheme K).Modules) where
  X₁ := nativeD5OriginalEndCechZeroModule K
  X₂ := nativeActualMeetEndModuleSheaf T
  X₃ := nativeD5OriginalEndCechZeroModule K
  f := 0
  g := 0
  zero := by simp

def nativeD5OriginalEndCechUnaugmentedLowWindow :
    ShortComplex ((literalSixChartScheme K).Modules) where
  X₁ := nativeD5OriginalEndCechZeroModule K
  X₂ := nativeD5OriginalCechProductModuleSheaf K (nativeActualMeetEndModuleSheaf T) 0
  X₃ := nativeD5OriginalCechProductModuleSheaf K (nativeActualMeetEndModuleSheaf T) 1
  f := 0
  g := nativeD5OriginalCechModuleDifferential K (nativeActualMeetEndModuleSheaf T) 0
  zero := by simp

#print axioms nativeD5OriginalEndCechZeroModule
#print axioms nativeD5OriginalEndCechZeroModule_isZero
#print axioms nativeD5OriginalEndSingleZeroLowWindow
#print axioms nativeD5OriginalEndCechUnaugmentedLowWindow
end HigherReconstruction.D5ActualAffine
end
