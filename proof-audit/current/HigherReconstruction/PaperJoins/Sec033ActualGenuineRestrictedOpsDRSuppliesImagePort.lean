import HigherReconstruction.PaperJoins.Sec033ActualRelativeNativeDRPiZeroNamedInputAndReflection

/-! Transport of the DR component input from the curvature locus of the
actual restricted operations to its concrete coefficient-image presentation.
The inverse used below is an inverse of the degreewise change of presentation,
never an inverse of the DR arrow. -/
noncomputable section
namespace HigherReconstruction.HRForms.RelativeWindowOps33
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.DR.Simplicial
variable {k : Type} [Field k] {A B : Ops k} (S : RelativeWindowOps33 A)
set_option maxHeartbeats 1250000
set_option maxRecDepth 3200

def genuineImageEquiv33 (n : ℕ) : (locus S.ops).obj n ≃ S.imageLocus33.obj n :=
  Equiv.ofBijective (S.includeMCLocus33.app n) (S.includeMCLocus_bijective33 n)

def recoverGenuineMC33 : Map S.imageLocus33 (locus S.ops) where
  app n := (S.genuineImageEquiv33 n).symm
  natural {n m} θ x := by
    apply (S.genuineImageEquiv33 n).injective
    calc
      S.genuineImageEquiv33 n ((locus S.ops).pull θ ((S.genuineImageEquiv33 m).symm x))
        = S.imageLocus33.pull θ (S.includeMCLocus33.app m ((S.genuineImageEquiv33 m).symm x)) :=
          (S.includeMCLocus33.natural θ _).symm
      _ = S.imageLocus33.pull θ x := congrArg _ ((S.genuineImageEquiv33 m).apply_symm_apply x)
      _ = S.genuineImageEquiv33 n ((S.genuineImageEquiv33 n).symm (S.imageLocus33.pull θ x)) :=
        ((S.genuineImageEquiv33 n).apply_symm_apply _).symm

theorem includeRecover33 (n : ℕ) (x : S.imageLocus33.obj n) :
    S.includeMCLocus33.app n (S.recoverGenuineMC33.app n x) = x :=
  (S.genuineImageEquiv33 n).apply_symm_apply x

variable (T : RelativeWindowOps33 B)

def genuineMCLift33 (f : Map S.imageLocus33 T.imageLocus33) :
    Map (locus S.ops) (locus T.ops) :=
  T.recoverGenuineMC33.after (f.after S.includeMCLocus33)

theorem imageInjOfGenuine33 (f : Map S.imageLocus33 T.imageLocus33)
    (h : Function.Injective (actualSimplicialComponents31 (S.genuineMCLift33 T f))) :
    Function.Injective (actualSimplicialComponents31 f) := by
  intro X Y
  refine Quotient.inductionOn₂ X Y ?_
  intro x y e
  have e' : actualSimplicialComponents31 (S.genuineMCLift33 T f)
      (Quotient.mk _ (S.recoverGenuineMC33.app 0 x)) =
      actualSimplicialComponents31 (S.genuineMCLift33 T f)
      (Quotient.mk _ (S.recoverGenuineMC33.app 0 y)) := by
    change Quotient.mk _ (T.recoverGenuineMC33.app 0
        (f.app 0 (S.includeMCLocus33.app 0 (S.recoverGenuineMC33.app 0 x)))) =
      Quotient.mk _ (T.recoverGenuineMC33.app 0
        (f.app 0 (S.includeMCLocus33.app 0 (S.recoverGenuineMC33.app 0 y))))
    rw [S.includeRecover33,S.includeRecover33]
    exact congrArg (actualSimplicialComponents31 T.recoverGenuineMC33) e
  have w := congrArg (actualSimplicialComponents31 S.includeMCLocus33) (h e')
  change Quotient.mk _ (S.includeMCLocus33.app 0 (S.recoverGenuineMC33.app 0 x)) =
      Quotient.mk _ (S.includeMCLocus33.app 0 (S.recoverGenuineMC33.app 0 y)) at w
  simpa only [S.includeRecover33] using w

#print axioms recoverGenuineMC33
#print axioms includeRecover33
#print axioms genuineMCLift33
#print axioms imageInjOfGenuine33
end HigherReconstruction.HRForms.RelativeWindowOps33

namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
open Grid.Sym.Power.Slice.Indexed LinearRoof
open NativeOddPhysicalRows31
open HigherReconstruction.DiagonalTower (Quasi)
open DR.Simplicial
set_option maxHeartbeats 1250000

/-- Only injectivity furnished by the two particular applications of DR
on the actual polynomial-form MC domains is requested. -/
structure ActualGenuineRestrictedOpsDR33 (k I K : Type) [Field k] [CharZero k]
    [DecidableEq I] [Fintype I] [Field K] [LinearOrder K] : Prop where
  inclusion : ∀ (P : Palette k I) (W : ℕ),
    (∀ r : ℤ,1≤r → Quasi (actualRelativeFixedInclusionChain33 P (W:ℤ) r)) →
    Function.Injective (actualSimplicialComponents31
      ((actualRelativeTargetWindows33 P .fixed (W:ℤ)).genuineMCLift33
        (actualRelativeTargetWindows33 P .odd (W:ℤ)) (actualRelativeInclusionMCMap33 P (W:ℤ))))
  selected : ∀ (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    (W : ℕ) (hw : 1<W)
    (hs : Swap ((Cubic.selected A o P).flow hw)) (hc : Core ((Cubic.selected A o P).flow hw) o),
    (∀ r:ℤ,∀ hr:1≤r,Quasi (actualRelativeFirstEvenChain33 A o P hw hr)) →
    Function.Injective (actualSimplicialComponents31
      ((actualRelativeSourceWindows33 (k:=k) o W).genuineMCLift33
        (actualRelativeTargetWindows33 P .even (W:ℤ))
        (actualSelectedRelativeNativeMCMap33 A o P hw hs hc)))

theorem genuineDR_suppliesImagePort33 {k I K : Type} [Field k] [CharZero k]
    [DecidableEq I] [Fintype I] [Field K] [LinearOrder K]
    (dr : ActualGenuineRestrictedOpsDR33 k I K) : ActualRelativeNativeDRPiZeroInput33 k I K where
  inclusion P W q := (actualRelativeTargetWindows33 P .fixed (W:ℤ)).imageInjOfGenuine33
    (actualRelativeTargetWindows33 P .odd (W:ℤ)) (actualRelativeInclusionMCMap33 P (W:ℤ))
    (dr.inclusion P W q)
  selected A o P W hw hs hc q := (actualRelativeSourceWindows33 (k:=k) o W).imageInjOfGenuine33
    (actualRelativeTargetWindows33 P .even (W:ℤ)) (actualSelectedRelativeNativeMCMap33 A o P hw hs hc)
    (dr.selected A o P W hw hs hc q)

#print axioms ActualGenuineRestrictedOpsDR33
#print axioms genuineDR_suppliesImagePort33
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
