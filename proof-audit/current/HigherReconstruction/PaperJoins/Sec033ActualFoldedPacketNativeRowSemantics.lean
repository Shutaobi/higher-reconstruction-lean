import HigherReconstruction.PaperJoins.Sec033ActualFoldedParityCommonCountablePacket
import HigherReconstruction.HHBarUnfoldBinary

/-! Every row of the transported wordwise strict parity Taylor packet
is the coefficient presentation of a row in the same actual native
folded Koszul dg algebra. Its full word identity takes exactly its
actual native folded differential and multiplication; its unit and
higher zero rows are literal. No artificial cochain target is used. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open Characteristic.K Characteristic.K.Axis.Residual Characteristic.K.Axis.Hyper
open Characteristic.K.HExt.KoszulModel
open Characteristic.Unfold
open BarTriangular BarVariation BarCoderivation
open scoped Classical
universe u v w
variable {k : Type u} [Field k] {I : Type v} [Fintype I] [DecidableEq I]
variable {A : Type w}
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

section Minimal
variable {g : A→ℤ} {u : A} {m : Ops k A}
omit [Fintype I] [DecidableEq I] in
theorem FoldedMinimalRows33.nativeParity33 (h : FoldedMinimalRows33 g u m) :
    Characteristic.Unfold.Parity g g 1 m := by
  intro w i hi
  exact h.grade w i hi

omit [Fintype I] [DecidableEq I] in
theorem FoldedMinimalRows33.nativeUnital33 (h : FoldedMinimalRows33 g u m) :
    Characteristic.Unfold.Unital g u m :=
  ⟨h.unitDegree,h.unary u,h.unitLeft,h.unitRight,h.higher⟩

omit [Fintype I] [DecidableEq I] in
theorem FoldedMinimalRows33.nativeSquare33 (h : FoldedMinimalRows33 g u m) :
    (insertionBar g m).comp (insertionBar g m)=0 := by
  apply Finsupp.lhom_ext
  intro i r
  have e : (Finsupp.single i r : Words k A) = r • word (FreeMonoid.toList i) := by
    change MonoidAlgebra.single i r=r • MonoidAlgebra.single i (1:k)
    rw [MonoidAlgebra.smul_single,smul_eq_mul,mul_one]
  change ((insertionBar g m).comp (insertionBar g m)) (Finsupp.single i r)=0
  rw [e,map_smul,LinearMap.comp_apply,h.square,smul_zero]

end Minimal

variable {b : I→P k I} {e : Bool} {g : A→ℤ} {u : A}
  {m : Ops k A} {F : Rows k I A}
namespace FoldedTaylorRows33
variable (t : FoldedTaylorRows33 b e g u m F)

def nativeRow33 (w : List A) : (HExt.model b e).c.X (foldedRowDegree33 g w) :=
  (into_onto b (F w) (t.grade w)).choose

theorem into_nativeRow33 (w : List A) :
    into b e (foldedRowDegree33 g w) (t.nativeRow33 w)=F w :=
  (into_onto b (F w) (t.grade w)).choose_spec

theorem nativeRow_zero33 (w : List A) (h : F w=0) : t.nativeRow33 w=0 := by
  apply into_inj b e (foldedRowDegree33 g w)
  rw [t.into_nativeRow33,h,map_zero]

theorem nativeRows_actualWordLaw33 (w : List A) :
    weigh F (insertionBar g m (word w)) =
      into b e (foldDegree33 (!foldedRowParity33 g w))
        (actualFoldDiff33 (nativeActualPeriodicDG33 b e) (foldedRowParity33 g w)
          (t.nativeRow33 w)) +
      ((splits w).map fun (q : List A × List A) =>
        koszulSign k (degree g q.1) •
          into b e (foldDegree33 (foldParitySum33 (foldedRowParity33 g q.1) (foldedRowParity33 g q.2)))
            (actualFoldMul33 (nativeActualPeriodicDG33 b e)
              (foldedRowParity33 g q.1) (foldedRowParity33 g q.2)
              (t.nativeRow33 q.1) (t.nativeRow33 q.2))).sum := by
  have h (v : List A) : into b e (foldDegree33 (foldedRowParity33 g v))
      (t.nativeRow33 v) = F v := t.into_nativeRow33 v
  simp only [into_foldedActualDiff33, into_foldedActualProduct33, h]
  exact t.chain w

include t in
theorem nativeRows_actualUnit33 :
    into b e 0 (HExt.model b e).u=F [u] :=
  (into_unit b e).trans t.unit.symm

theorem nativeRows_actualHigherZero33 (w : List A) (hu : u∈w) (hw : 2≤w.length) :
    t.nativeRow33 w=0 :=
  t.nativeRow_zero33 w (t.higher w hu hw)

end FoldedTaylorRows33

#print axioms FoldedMinimalRows33.nativeParity33
#print axioms FoldedMinimalRows33.nativeUnital33
#print axioms FoldedMinimalRows33.nativeSquare33
#print axioms FoldedTaylorRows33.into_nativeRow33
#print axioms FoldedTaylorRows33.nativeRows_actualWordLaw33
#print axioms FoldedTaylorRows33.nativeRows_actualUnit33
#print axioms FoldedTaylorRows33.nativeRows_actualHigherZero33
end HigherReconstruction.ContactDescent.Small
