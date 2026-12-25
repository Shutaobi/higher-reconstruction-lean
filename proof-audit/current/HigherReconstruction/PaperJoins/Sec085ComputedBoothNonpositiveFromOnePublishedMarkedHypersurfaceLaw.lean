import HigherReconstruction.PaperJoins.Sec085AnyGenuineMarkedBoothWitnessGivesSameWordH
import HigherReconstruction.PaperJoins.Sec085ActualOriginalBoothComparisonInNativeWord
import HigherReconstruction.PaperJoins.Sec085NativeActualBoothPerfectExtensionAtLiteralWord

/-! A single fieldwise literature schema replaces independent nonpositive
assumptions on the two chosen hypersurfaces. It asserts that some genuinely
marked comparison into the literal enhanced Word category realizes Booth
6.4.6, with the actual ordinary coefficient action on the original column.
It says nothing about the paper's Keller source, c,d, or reconstruction.
The explicit chain map constructed from the free R-stalk and the comparison
of *all* normalized h-choices in this same chart are internal results. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open ResidueDual.Node.Chart Characteristic.K.HExt.Polar BRTV BRTV.Fibre
open FormalDiagonalHessian BRTV.SYStalk.OmegaCup31 BRTV.SYStalk.CWArityRows31
set_option autoImplicit false
set_option maxRecDepth 14000

/-- Marked chart form of Booth, Setup 6.1.5, Definition 6.4.1 and Theorem
6.4.6, in the marked Drinfeld/BCL presentation (BCL Prop. 9.6 and
Remark 9.7). This is a hypothesis at the fixed field k, not an assertion
that it holds at every field. Booth §2 fixes an algebraically closed field
of characteristic zero. A citation alone need not cover other fields. -/
def PublishedBooth646OnMarkedHypersurfaceWord85 (k : Type) [Field k] : Prop :=
  ∀ (I R M : Type) [Fintype I] [CommRing R] [Algebra k R]
    [IsLocalRing R] [IsNoetherianRing R] [IsDomain R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] [Module k M] [IsScalarTower k R M],
    Nonempty (Equation k I R) → PrimeGrowth.Hypersurface.Dimension R 3 →
    Depth.AtLeast R M 3 →
    ∃ C : NativeLiteralWordBoothComparison85 k R M,
      ∀ n : ℤ, n ≤ 0 → Function.Bijective (C.onH n)

/-- Nonpositivity for the actual free-stalk-epsilon chain map, not a fresh
working hypothesis on it: recognize the same marked chart first, then
use the previously proved all-grade independence of normalization. -/
theorem actualOriginalBoothNonpositiveFromUniformPublished64685
    (k R M I : Type) [Field k] [CommRing R] [Algebra k R] [Fintype I]
    [DecidableEq I] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module k M]
    [IsScalarTower k R M] (E : Equation k I R)
    (cw : CW93PublishedFiniteStatement31 k R)
    (pub : PublishedBooth646OnMarkedHypersurfaceWord85 k) :
    NativeActualLiteralBoothWordNonpositive85 k R M
      (actualOriginalBoothLiteralWordComparison85 k R M) := by
  intro d depth
  exact actualOriginalLiteralBoothAnyNamedWitnessSuffices85
    (BRTV.Fibre.ofEquiv E.coords) cw (actualOriginalBoothLiteralWordComparison85 k R M)
    (pub I R M ⟨E⟩ d depth)

#print axioms actualOriginalBoothNonpositiveFromUniformPublished64685
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end
