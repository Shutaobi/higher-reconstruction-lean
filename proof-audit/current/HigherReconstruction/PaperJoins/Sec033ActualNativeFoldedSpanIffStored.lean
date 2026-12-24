import HigherReconstruction.PaperJoins.Sec033ActualNativeFoldedSpanToStoredPacket
import HigherReconstruction.PaperJoins.Sec033ActualFoldedPacketNativeRowSemantics

/-! The converse direction for comparing minimal models *after* transport.
Recover an actual common strict parity cochain span from one stored packet by
the faithful degreewise native inclusion. The original source operations, both
maps' individual rows, the specified unit and both unary maps are preserved. -/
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
open BarTriangular BarVariation BarCoderivation
open scoped Classical
universe u v v' w
set_option maxHeartbeats 1300000
set_option maxRecDepth 4000

section Morphism
variable {k : Type u} [Field k] {I : Type v} [Fintype I] [DecidableEq I]
  {A : Type w} {b : I→P k I} {e : Bool} {g : A→ℤ} {p : A} {m : Ops k A}
  {F : Rows k I A}

private theorem nativeUnitCastOfRead33 (b : I→P k I) (e : Bool) {l r : ℤ} (h : l=r)
    (x : (HExt.model b e).c.X l) (y : (HExt.model b e).c.X r)
    (eq : into b e l x=into b e r y) : (h ▸ x)=y := by
  cases h
  exact into_inj b e l eq

theorem FoldedTaylorRows33.readNative_eq33 (t : FoldedTaylorRows33 b e g p m F) :
    readNativeFoldedRows33 b e g (fun w=>t.nativeRow33 w)=F := by
  funext w
  exact t.into_nativeRow33 w

theorem FoldedTaylorRows33.toNativeTaylorLaws33
    (t : FoldedTaylorRows33 b e g p m F) (hm : FoldedMinimalRows33 g p m) :
    NativeFoldedTaylorLaws33 b e g p m (fun w=>t.nativeRow33 w) := by
  refine ⟨t.nativeRow_zero33 [] t.empty,?_,?_,t.nativeRows_actualHigherZero33⟩
  · intro w
    rw [t.readNative_eq33]
    exact t.nativeRows_actualWordLaw33 w
  · have hdeg : degree g [p]= -1 := by
      change g p+0= -1
      rw [add_zero,hm.unitDegree]
    have h : foldDegree33 (foldedRowParity33 g [p])=0 := by
      change foldDegree33 (decide ((degree g [p]+1)%2=1))=0
      rw [hdeg]
      decide
    refine ⟨h,nativeUnitCastOfRead33 b e h _ _ ?_⟩
    exact (t.into_nativeRow33 [p]).trans t.nativeRows_actualUnit33.symm
end Morphism

section Span
variable {k : Type u} [Field k] {I : Type v} [Fintype I] [DecidableEq I]
  {B : Type v'} [Fintype B] [DecidableEq B]
  {J : Bool→Type} [∀ a,Fintype (J a)] {p : Sigma J}
  {b : I→P k I} {c : B→P k B} {e : Bool}

theorem FoldedCommon33.toNativeSpan33 (h : FoldedCommon33 J p e b c) :
    Nonempty (NativeCommonStrictParitySpan33 b c e J p) := by
  obtain ⟨m,hm,F,t,G,s,qt,qs⟩ := h
  refine ⟨{ op := m
            bar := ⟨hm.empty,hm.unary,hm.nativeParity33,hm.nativeSquare33,hm.nativeUnital33⟩
            left := fun w=>t.nativeRow33 w
            right := fun w=>s.nativeRow33 w
            leftLaw := t.toNativeTaylorLaws33 hm
            rightLaw := s.toNativeTaylorLaws33 hm
            lc := fun a j=>(t.cycle_exists33 hm a j).choose
            rc := fun a j=>(s.cycle_exists33 hm a j).choose
            lUnary := ?_
            rUnary := ?_
            lQuasi := qt
            rQuasi := qs }⟩
  · intro a j
    exact (t.cycle_exists33 hm a j).choose_spec.trans (t.into_nativeRow33 [⟨a,j⟩]).symm
  · intro a j
    exact (s.cycle_exists33 hm a j).choose_spec.trans (s.into_nativeRow33 [⟨a,j⟩]).symm

theorem nativeFoldedSpan_iff_stored33 :
    Nonempty (NativeCommonStrictParitySpan33 b c e J p) ↔ FoldedCommon33 J p e b c :=
  ⟨fun ⟨s⟩=>s.toFoldedCommon33,FoldedCommon33.toNativeSpan33⟩
end Span

#print axioms FoldedTaylorRows33.readNative_eq33
#print axioms FoldedTaylorRows33.toNativeTaylorLaws33
#print axioms FoldedCommon33.toNativeSpan33
#print axioms nativeFoldedSpan_iff_stored33
end HigherReconstruction.ContactDescent.Small
