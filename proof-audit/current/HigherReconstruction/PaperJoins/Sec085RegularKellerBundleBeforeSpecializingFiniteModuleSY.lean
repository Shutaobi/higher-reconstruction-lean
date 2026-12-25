import HigherReconstruction.PaperJoins.Sec085ChosenSamePerfectSourceRegularAllGrades
import HigherReconstruction.PaperJoins.Sec085NativeActualBoothPerfectExtensionAtLiteralWord

/-! The marker is exactly the original left column over the
chosen Q, and the old strict map is built from its actual native
dg lift. There is no arbitrary readMap, inverse coordinate choice
on all outgoing maps, or extra assertion on Λ coefficients. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive HHPrimitive.COS HHBarMap.DGSide Periodic
open Periodic.Cat Periodic.Cat.DG
open FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing ResidueDual.Node.Chart OneCurve.Four
open Characteristic.K.HExt.Polar BRTV BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed BoundedCoh KoszulBounded31
open SYStalk.OmegaCup31 Hyperbolic PointRecovery.Morita
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1700000
variable (k R M : Type) [Field k] [CharZero k] [CommRing R] [Algebra k R]
  [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
  [AddCommGroup M] [Module R M] [Module.Finite R M]
  [Module k M] [IsScalarTower k R M] [Nontrivial ((C R M).A k)]
variable (K : _root_.HigherReconstruction.Periodic.Cat.Perfect.{0,1} k)
local notation "Dfull" => actualKellerOriginalSourceDG85 k R M

/-- This is definitionally the marked object used by the original regular
functor record, for any given finite-module realization S. -/
abbrev nativeRLPExactColumnObject85 (S : ActualFiniteModuleSYRealization85 k R) :
    S.Y.O := @S.Γ (FreeComponent.Column R M) _ _ (ExactImage.finiteColumn R M)

abbrev nativeRLPExactColumnAction85 (S : ActualFiniteModuleSYRealization85 k R) :=
  StrictDG (Dfull).W (Dfull).d
    (S.Y.B.endDG (nativeRLPExactColumnObject85 k R M S)).W
    (S.Y.B.endDG (nativeRLPExactColumnObject85 k R M S)).d

/-- The old result type with its exact subtype, given a short name *before*
specializing the finite-module realization. Both coordinates are included:
the object is literally the marked column and all H^n actions agree. -/
abbrev nativeRLPExactRegularRead85 (S : ActualFiniteModuleSYRealization85 k R)
    (P₀ : _root_.HigherReconstruction.Periodic.Cat.Perfect.{0,1} k)
    (act : nativeRLPExactColumnAction85 k R M S) :=
  {u : ActualRegularBoothFunctorAtQuotient85 S P₀ M //
    u.f u.Q = nativeRLPExactColumnObject85 k R M S ∧
      ∀ (n : ℤ) (z : COS.H Dfull n),
        u.column.transport n (u.F.atDeg u.Q u.Q n
          ((P₀.perf Dfull).B.cohom u.Q u.Q n (u.src.f.onH n z))) =
          S.Y.B.cohom (nativeRLPExactColumnObject85 k R M S)
            (nativeRLPExactColumnObject85 k R M S) n (act.onH n z)}

/-- Construct the original regular record while its finite-module world and
action are variables. Thus elaboration of the constructor never needs to
unfold the geometric chain-level implementation of the SY category. -/
def actualChosenKellerRegularBundleForGivenFiniteModuleSY85
    (S : ActualFiniteModuleSYRealization85 k R)
    (F : KellerTabuada410ModelFrame85 (NativeLargeDGCat85 k))
    (a : ChosenPhysicalKellerRegularSource85 F K Dfull)
    (act : nativeRLPExactColumnAction85 k R M S)
    (fib : F.MoritaFibrant (nativeOriginalLiftedWorld85 S.Y))
    (read : _root_.HigherReconstruction.Periodic.Cat.DG.GenuineOldPeriodicDGRead85 S.Y.B) :
    nativeRLPExactRegularRead85 k R M S K.selectInitialSourceRawFlags85 act := by
  let q₁ : S.Y.O := nativeRLPExactColumnObject85 k R M S
  let psi : KellerOneObjectAction85 Dfull S.Y := ⟨q₁,act⟩
  let G := actualSelectedKellerStrictRegularLiftAndAllGrades85 (Y:=S.Y) a psi fib read
  let m : S.Y.G.Iso (G.val.obj a.q) q₁ 0 := Classical.choose G.property
  have hm := Classical.choose_spec G.property
  let u : ActualRegularBoothFunctorAtQuotient85 S K.selectInitialSourceRawFlags85 M :=
    { f := G.val.obj
      F := G.val.graded
      Q := a.q
      gen := a.generator
      arrow := G.val.dg
      src := a.edge
      column := m }
  exact ⟨u,hm.1,hm.2⟩

#print axioms actualChosenKellerRegularBundleForGivenFiniteModuleSY85
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end
