import HigherReconstruction.DiagonalBRTVActualGivenPerfRecoveredFromPrintedEnds21
import HigherReconstruction.DiagonalSelectedComplexCall
import HigherReconstruction.DiagonalSelectedTwCycle
import HigherReconstruction.PaperJoins.Sec031CFActualGlobalChartFromFinitePhysicalRelations
import HigherReconstruction.PaperJoins.Sec031PointedCFQMorphismChosenPaletteA5

/-! Original #8819 supported dg equivalence to the split profile and its
smallest stable comparison. The dg zigzag obtained from p is consumed once
by #8819; no second comparison, inverse functor or primitive marking is
supplied. The ring isomorphism without stabilization has the additional
equal-ambient-dimension hypothesis. This is a same-field theorem. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open FormalDiagonalHessian DiagonalMixed DiagonalDGA PointRecovery.Morita
open Axis.MatrixBar.FirstJet BoundedCoh SYStalk.OmegaCup31
open Characteristic.K Characteristic.K.HExt.Unary Characteristic.K.HExt.Unary.Monomial
open Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open ContactDescent.Small ContactDescent.Small.Bridge
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison PolyComparison.Flow
open ContactFormal.HKR.CF.Laurent.Angle Motion Motion.Stokes Motion.Stokes.Configuration
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
  (CF9CofreeCoordinates31)
open ResidueDual.Node.Chart (fixedLabels)
open ResidueDual.Node.Chart.OneWidth

set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 9000

private theorem original_sqrt_of_root_condition21 {k : Type} [Field k]
    (roots : ∀ p : Polynomial k, p.natDegree ≠ 0 → ∃ a : k, p.IsRoot a) :
    ∃ a : k, a * a = -1 := by
  let q : Polynomial k := Polynomial.X ^ 2 + Polynomial.C (1:k)
  have degree : q.natDegree = 2 := Polynomial.natDegree_X_pow_add_C
  obtain ⟨a, ha⟩ := roots q (by omega)
  have h : a*a+1 = 0 := by
    simpa [Polynomial.IsRoot, q, pow_two] using ha
  refine ⟨a, ?_⟩
  calc
    a*a = (a*a+1)-1 := by simp
    _ = -1 := by rw [h,zero_sub]

variable {k l I J : Type} [Field k] [CharZero k] [Field l] [CharZero l] [LinearOrder l]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {V V' : Type} [Fintype V] [Fintype V']
  {R R' : Type} [CommRing R] [CommRing R'] [_root_.Algebra k R] [_root_.Algebra k R']
  [IsLocalRing R] [IsLocalRing R']
  {S T : Type} [AddCommGroup S] [Module l S] [AddCommGroup T] [Module l T]

theorem actualGivenPerf_physical_signed_profile21
    (A : Split k I V) (B : Split k J V')
    (e : R ≃ₐ[k] Hyp A.potential) (e' : R' ≃ₐ[k] Hyp B.potential)
    (nz : A.potential ≠ 0) (nz' : B.potential ≠ 0)
    (hNamed : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (hCW : CW93PublishedFiniteStatement31 k R) (hCW' : CW93PublishedFiniteStatement31 k R')
    (hStacks : Fibre.NativeDepthSingletonExtendStacks090R31 (P k I))
    (hStacks' : Fibre.NativeDepthSingletonExtendStacks090R31 (P k J))
    (p : OnPerfect (actualSYReferenceSingularity31 k (R:=R)).supported
      (actualSYReferenceSingularity31 k (R:=R')).supported)
    (H : Hoch.Uniform.{0,0} k)
    (roots : ∀ f : Polynomial k, f.natDegree ≠ 0 → ∃ a : k, f.IsRoot a)
    (scalar : l →+* k) (pos : (0:l)<1) (τ : l) (hτ : τ ≠ 0)
    (mass : (b m : ℕ) → Top b m → l)
    (moments : ∀ b m c, NativeMomentSingleDonor31.rows l b m c = 0 →
      NativeMomentSingleDonor31.masses τ (mass b m) c = 0)
    (F : CF9CofreeCoordinates31 l A.residual S T (fixedLabels A.residual) (A.normalized.ordered l))
    (linear9 : F.LiteralCorestriction31 mass) (hCF : F.QD.comp F.U = F.U.comp F.QT)
    (ex : Existence k A.residual) (along : Along k A.residual B.residual)
    (cmp : Uniqueness.{0,0} k) (cos : Graph.COS41.{0,0} k)
    (dr : A.o.isSome = true → DRComponentInput k A.residual)
    (dr' : DR22 (A.normalized.ordered k) (fixedLabels A.residual) (width A.residual)) :
    A.SameProfile B ∧ A.SmallerIsomorphic B ∧
      (Fintype.card I = Fintype.card J → Nonempty (R ≃ₐ[k] R')) := by
  have sq := original_sqrt_of_root_condition21 roots
  have r := actualGivenPerf_recoveredFromPrintedLiteralEnds21 A B e e' nz nz'
    hNamed hCW hCW' hStacks hStacks' p H (fun _ => sq) (fun _ => sq)
  obtain ⟨μ,_,_,_,hm⟩ :=
    NativeMomentSingleDonor31.actual_global_chart31 pos τ hτ mass moments
  have c : Contact A.normalized.h B.normalized.h := by
    refine A.normalized.from_ordered_complex B.normalized μ scalar ?_ (B.normalized.ordered k)
      ex along cmp cos dr dr' r
    apply (Unsuspend.dictionary μ (fixedLabels A.residual) (A.normalized.ordered l)).mpr
    exact F.actualA5_of_pointed_Q31 μ mass hm linear9 hCF
  have original : Contact A.h B.h :=
    A.residual_contact.trans (c.trans B.residual_contact.symm)
  have profile : A.SameProfile B := ⟨original,(A.parity_iff B).mpr r.2.1⟩
  refine ⟨profile,A.stabilize B roots profile,?_⟩
  intro dimension
  obtain ⟨q⟩ := (A.fixed_ambient B roots profile dimension).quotient
  exact ⟨(e.trans q).trans e'.symm⟩

#print axioms actualGivenPerf_physical_signed_profile21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
