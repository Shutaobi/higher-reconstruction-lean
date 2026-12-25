import HigherReconstruction.PaperJoins.Sec085Keller410NativeRightAtSameLiteralWord
import HigherReconstruction.PaperJoins.Sec085OriginalSYPreAndKaroubiFromConstructedOrlov

/-! Same original right-source model and same literal B, without a new
ordinary-Karoubi or exact-SY-pretriangulation premise. Both fibrancy
conditions follow from the original projective quartet to free matrix
factorizations. The only model-theoretic inputs in the last step are
the actual chosen per_dg cofibration and target coordinate dictionary,
the genuine quotient q/split-completion ι universal morphisms, and
Booth's nonpositive theorem for the same B. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open CategoryTheory PointRecovery.Morita
universe u v w j
set_option autoImplicit false

theorem actualHZeroKaroubianOfNativeSplitClosed85
    {k : Type u} [Field k] {O : Type v} (L : Table.{u,u,v} k O)
    (h : Table.Karoubi.closed L) : GenuineHZeroKaroubian85 (Table.OriginalHZeroObj31 L) := by
  intro X p hp
  obtain ⟨Z,i,r,h₁,h₂⟩ := h X.val p hp
  exact ⟨⟨Z⟩,i,r,h₁,h₂⟩

namespace Modifying
open HHPrimitive HHPrimitive.COS HHBarMap.DGSide Periodic
open Periodic.Cat Periodic.Cat.DG
open FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing ResidueDual.Node.Chart OneCurve.Four
open Characteristic.K.HExt.Polar BRTV BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed BoundedCoh KoszulBounded31
open SYStalk.OmegaCup31 Hyperbolic PointRecovery.Morita
set_option autoImplicit false
set_option maxRecDepth 17000
set_option maxHeartbeats 2200000
section OriginalTarget
variable (k R : Type) [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
local notation "S₀" => actualSYReferenceSingularity31 k (R:=R)

/-- The ordinary idempotent-completeness statement concerns only R,
so its formulation as a function of a formal presentation may use this
single, given E. No theorem for all unrelated rings is assumed. -/
theorem actualSYAndOrdinaryFibrancyAtOriginalEquation85
    {I : Type} [Fintype I] [DecidableEq I] (E : Equation k I R)
    (hDr : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (cw : CW93PublishedFiniteStatement31 k R)
    (st : NativeDepthSingletonExtendStacks090R31 (P k I)) :
    (S₀).model.dg.Pretriangulated ∧ BoothKY438OnOrdinaryFormalHypersurface85 k R := by
  have h := actualSYOriginalPreAndKaroubiFromConstructedOrlov85 E hDr cw st
  let s := BRTV.Fibre.ofEquiv (F:=E.F) E.coords
  letI : IsNoetherianRing R := s.noetherian
  have hk := actualHZeroKaroubianOfNativeSplitClosed85 (S₀).model.dg h.2
  have ho : GenuineHZeroKaroubian85 (SecondDerived31 R) :=
    actualOriginalKaroubiAfterEquivalence85 (actualSYReferenceSecondEquiv31 k s cw).symm hk
  refine ⟨h.1,?_⟩
  intro _ _ _ _
  exact ho

end OriginalTarget
section ExactRight
variable (k R M : Type) [Field k] [CharZero k] [CommRing R] [Algebra k R]
  [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
  [AddCommGroup M] [Module R M] [Module.Finite R M]
  [Module k M] [IsScalarTower k R M] [Nontrivial ((C R M).A k)]
variable (Perf : Periodic.Cat.Perfect.{0,1} k)
local notation "Dfull" => actualKellerOriginalSourceDG85 k R M
local notation "SΓ" => actualOriginalSYChosenFiniteModuleQuotient85 k R
local notation "Qcol" => actualKellerOriginalRegularColumn85 k R M
local notation "S₀" => actualSYReferenceSingularity31 k (R:=R)

def actualNativeBoothLiteralRightFromGenuineKellerAndOriginalQuartet85
    {I : Type} [Fintype I] [DecidableEq I] (E : Equation k I R)
  (hDr : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
  (cw : CW93PublishedFiniteStatement31 k R)
  (st : NativeDepthSingletonExtendStacks090R31 (P k I))
  {V : Type w} [CategoryTheory.Category.{j} V] {F : KellerTabuada410ModelFrame85 V}
  (a : GenuineKellerRightSource85 F Perf Dfull)
  (b : GenuineKellerRightTarget85 a (SΓ).Y)
  (descent : Descends (Perf.perf Dfull).B (Perf.model Dfull).W
    (Perf.model Dfull).q (Perf.perf Dfull).G.Intrinsic
    ((SΓ).Y.B.full ((SΓ).Y.G.thickOf Qcol)))
  (ext : ExtendsTo (Perf.model Dfull).W (Perf.model Dfull).Z.B
    (Perf.model Dfull).ι ((SΓ).Y.B.full ((SΓ).Y.G.thickOf Qcol)))
    (B : NativeLiteralWordBoothComparison85 k R M)
    (nonpos : NativeActualLiteralBoothWordNonpositive85 k R M B) :
    ActualNativeBoothLiteralRightInput85 k R M Perf :=
  let h := actualSYAndOrdinaryFibrancyAtOriginalEquation85 k R E hDr cw st
  actualNativeBoothLiteralRightFromKeller410KY438_85 (V:=V) (F:=F) k R M Perf E cw h.2 h.1
    a b descent ext B nonpos

end ExactRight
#print axioms actualSYAndOrdinaryFibrancyAtOriginalEquation85
#print axioms actualNativeBoothLiteralRightFromGenuineKellerAndOriginalQuartet85
end Modifying
#print axioms actualHZeroKaroubianOfNativeSplitClosed85
end HigherReconstruction.PeifferBar.Adjoined
end
