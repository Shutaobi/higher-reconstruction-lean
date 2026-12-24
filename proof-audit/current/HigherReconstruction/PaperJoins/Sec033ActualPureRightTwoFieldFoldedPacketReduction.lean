import HigherReconstruction.PeifferJetTransfer
import HigherReconstruction.PaperJoins.Sec033ActualPureRightJetDescentLabels
import HigherReconstruction.PaperJoins.Sec033ActualFoldedParityCommonCountablePacket

/-! Transfer exact right equality across the SAME two coefficient
embeddings, not contact equivalence. The common coefficient field
need not be algebraically closed. We ascend an actual right
automorphism to the common overfield and descend its actual fixed
unit jets to the original algebraically closed field. -/
noncomputable section
namespace HigherReconstruction.ContactDescent
open scoped TensorProduct
open Characteristic.K.HExt.Polar MvPowerSeries Moser.AffineZariski
universe a u v w z
variable {k : Type u} [Field k] {I : Type w} [Fintype I] {J : Type z} [Fintype J]
set_option maxHeartbeats 1250000
set_option maxRecDepth 3800

def RightEq33 (F : MvPowerSeries I k) (G : MvPowerSeries J k) : Prop :=
  ∃ e : MvPowerSeries J k ≃ₐ[k] MvPowerSeries I k,e G=F

variable (k₀ : Type a) (k : Type u) (K : Type v)
    [Field k₀] [Field k] [Field K] [Algebra k₀ k] [Algebra k₀ K]

theorem Amalgam.rightTransfer33 (d : Amalgam k₀ k K) (ch : ChevalleyOpen k)
    (nul : Moser.InverseLimit.AffineNullstellensatz k)
    (card : Fintype.card I=Fintype.card J)
    (F : MvPowerSeries I k₀) (G : MvPowerSeries J k₀)
    (h : RightEq33 (MvPowerSeries.map (algebraMap k₀ K) F)
      (MvPowerSeries.map (algebraMap k₀ K) G)) :
    RightEq33 (MvPowerSeries.map (algebraMap k₀ k) F)
      (MvPowerSeries.map (algebraMap k₀ k) G) := by
  letI : Algebra k d.L := d.left.toAlgebra
  letI : Algebra K d.L := d.right.toAlgebra
  obtain ⟨e,he⟩ := h
  let E := Disk.extendEquiv e d.L
  refine Disk.right_descent_labels33 d.L ch nul card.symm _ _ E ?_
  change E (MvPowerSeries.map d.left (MvPowerSeries.map (algebraMap k₀ k) G))=
    MvPowerSeries.map d.left (MvPowerSeries.map (algebraMap k₀ k) F)
  rw [d.series k₀ k K,d.series k₀ k K]
  change Disk.extendEquiv e d.L (MvPowerSeries.map (algebraMap K d.L) (MvPowerSeries.map (algebraMap k₀ K) G))=
    MvPowerSeries.map (algebraMap K d.L) (MvPowerSeries.map (algebraMap k₀ K) F)
  rw [Disk.natural,he]

theorem rightTransfer33 (ch : ChevalleyOpen k)
    (nul : Moser.InverseLimit.AffineNullstellensatz k)
    (card : Fintype.card I=Fintype.card J)
    (F : MvPowerSeries I k₀) (G : MvPowerSeries J k₀)
    (h : RightEq33 (MvPowerSeries.map (algebraMap k₀ K) F)
      (MvPowerSeries.map (algebraMap k₀ K) G)) :
    RightEq33 (MvPowerSeries.map (algebraMap k₀ k) F)
      (MvPowerSeries.map (algebraMap k₀ k) G) := by
  obtain ⟨d⟩ := amalgamation k₀ k K
  exact d.rightTransfer33 k₀ k K ch nul card F G h

#print axioms Amalgam.rightTransfer33
#print axioms rightTransfer33
end HigherReconstruction.ContactDescent

namespace HigherReconstruction.ContactDescent.Small
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open Characteristic.K Characteristic.K.Axis.Residual Characteristic.K.Axis.Hyper
open Moser.AffineZariski
open scoped Classical
universe u v w z
variable {k : Type u} {K : Type v} [Field k] [Field K] {I : Type w} [Fintype I]
  {B : Type z} [Fintype B] {J : Bool→Type} [∀ a,Fintype (J a)]
  {unit : Sigma J} {e : Bool}
variable {f : P k I} {g : P k B} {b : I→P k I} {c : B→P k B}
set_option maxHeartbeats 1250000
set_option maxRecDepth 4000

/-- All original physical equation/splitting and actual common
strict parity comparison data are transported together. The final
back arrow is pure right equivalence, not a contact multiplier. -/
theorem foldedReducePoint33 (ext : Universal k K) (ch : ChevalleyOpen k)
    (nul : Moser.InverseLimit.AffineNullstellensatz k)
    (card : Fintype.card I=Fintype.card B)
    (sp : Splits f b) (db : HExt.Deep b) (sq : Splits g c) (dc : HExt.Deep c)
    (z : FoldedCommon33 J unit e b c) :
    ∃ (f' : P K I) (g' : P K B) (b' : I→P K I) (c' : B→P K B),
      Splits f' b' ∧ HExt.Deep b' ∧ Splits g' c' ∧ HExt.Deep c' ∧
      FoldedCommon33 J unit e b' c' ∧ (RightEq33 f' g' → RightEq33 f g) := by
  obtain ⟨D,hf,_,hg,_,v⟩ := z.packet33 sp db sq dc
  obtain ⟨L,_,D₀,ι,hD,_,w⟩ := D.transport33 v ext
  have hf₀ : MvPowerSeries.map L.subtype D₀.left.f=f := by
    have h := congrArg (fun D : FoldedPacket33 k I B e J=>D.left.f) hD
    exact h.trans hf
  have hg₀ : MvPowerSeries.map L.subtype D₀.right.f=g := by
    have h := congrArg (fun D : FoldedPacket33 k I B e J=>D.right.f) hD
    exact h.trans hg
  refine ⟨(D₀.change33 ι).left.f,(D₀.change33 ι).right.f,
    (D₀.change33 ι).left.b,(D₀.change33 ι).right.b,
    w.source.split,w.source.deep,w.target.split,w.target.deep,w.common33,?_⟩
  intro p
  letI : Algebra L k := L.subtype.toAlgebra
  letI : Algebra L K := ι.toAlgebra
  have t := ContactDescent.rightTransfer33 L k K ch nul card D₀.left.f D₀.right.f p
  change RightEq33 (MvPowerSeries.map L.subtype D₀.left.f)
    (MvPowerSeries.map L.subtype D₀.right.f) at t
  rw [hf₀,hg₀] at t
  exact t

#print axioms foldedReducePoint33
end HigherReconstruction.ContactDescent.Small
