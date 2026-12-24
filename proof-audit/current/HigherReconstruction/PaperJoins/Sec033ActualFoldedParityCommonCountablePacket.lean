import HigherReconstruction.PaperJoins.Sec033ActualFoldedParityUnaryInverseMatrix
import HigherReconstruction.PeifferCountDiagram

/-! The same two chosen actual folded point algebras and all strict
parity Taylor rows, including the specified unit and both true
cohomology inverse matrices, are captured over one countable
coefficient field. This is stricter than the old unmarked packet
using integer-graded maps alone: the two transported maps satisfy
the literal folded operations with the actual u inverse. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open Characteristic.K Characteristic.K.Axis.Residual Characteristic.K.Axis.Hyper
open BarTriangular BarVariation BarCoderivation
open scoped Classical
universe u v w z
variable {k : Type u} {K : Type v} [Field k] [Field K] {I : Type w} [Fintype I]
variable {B : Type z} [Fintype B] {J : Bool→Type} [∀ a,Fintype (J a)]
variable {e : Bool} {unit : Sigma J}
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000

structure FoldedSideData33 (k I : Type*) [Field k] [Fintype I]
    (e : Bool) (J : Bool→Type) where
  f : P k I
  b : I→P k I
  out : Rows k I (Sigma J)
  inv : FoldedWitness33 k I e J

namespace FoldedSideData33
variable (D : FoldedSideData33 k I e J)

def change33 (ι : k→+* K) : FoldedSideData33 K I e J :=
  ⟨MvPowerSeries.map ι D.f,columns ι D.b,changeRows ι D.out,changeFoldedWitness33 ι D.inv⟩

structure Valid33 (u : Sigma J) (m : Ops k (Sigma J)) : Prop where
  split : Splits D.f D.b
  deep : HExt.Deep D.b
  morphism : FoldedTaylorRows33 D.b e (foldedSusp33 J) u m D.out
  inverse : FoldedGood33 e D.out D.inv

theorem valid_iff33 (ι : k→+* K) (u : Sigma J) (m : Ops k (Sigma J)) :
    (D.change33 ι).Valid33 u (ops ι m) ↔ D.Valid33 u m := by
  constructor
  · intro v
    exact ⟨(split_iff ι _ _).mp v.split,(deep_iff ι _).mp v.deep,
      (foldedTaylor_iff33 ι).mp v.morphism,(foldedGood_iff33 ι _).mp v.inverse⟩
  · intro v
    exact ⟨(split_iff ι _ _).mpr v.split,(deep_iff ι _).mpr v.deep,
      (foldedTaylor_iff33 ι).mpr v.morphism,(foldedGood_iff33 ι _).mpr v.inverse⟩

theorem cover33 : Cover (fun L : Subfield k=>∃ D₀ : FoldedSideData33 L I e J,
    D₀.change33 L.subtype=D) := by
  refine Cover.imp (((Cover.series D.f).both (Cover.columns D.b)).both
    ((Cover.outputs D.out).both (Cover.foldedInverses33 D.inv))) ?_
  rintro L ⟨⟨⟨f,hf⟩,⟨b,hb⟩⟩,⟨⟨r,hr⟩,⟨N,hN⟩⟩⟩
  refine ⟨⟨f,b,r,N⟩,?_⟩
  dsimp only [change33]
  rw [hf,hb,hr,hN]

end FoldedSideData33

structure FoldedPacket33 (k I B : Type*) [Field k] [Fintype I] [Fintype B]
    (e : Bool) (J : Bool→Type) where
  m : Ops k (Sigma J)
  left : FoldedSideData33 k I e J
  right : FoldedSideData33 k B e J

namespace FoldedPacket33
variable (D : FoldedPacket33 k I B e J)

def change33 (ι : k→+* K) : FoldedPacket33 K I B e J :=
  ⟨ops ι D.m,D.left.change33 ι,D.right.change33 ι⟩

structure Valid33 (u : Sigma J) : Prop where
  minimal : FoldedMinimalRows33 (foldedSusp33 J) u D.m
  source : D.left.Valid33 u D.m
  target : D.right.Valid33 u D.m

theorem valid_iff33 (ι : k→+* K) (u : Sigma J) :
    (D.change33 ι).Valid33 u ↔ D.Valid33 u := by
  constructor
  · intro h
    exact ⟨(foldedMinimal_iff33 ι _ _ _).mp h.minimal,
      (D.left.valid_iff33 ι _ _).mp h.source,(D.right.valid_iff33 ι _ _).mp h.target⟩
  · intro h
    exact ⟨(foldedMinimal_iff33 ι _ _ _).mpr h.minimal,
      (D.left.valid_iff33 ι _ _).mpr h.source,(D.right.valid_iff33 ι _ _).mpr h.target⟩

theorem cover33 : Cover (fun L : Subfield k=>∃ D₀ : FoldedPacket33 L I B e J,
    D₀.change33 L.subtype=D) := by
  refine Cover.imp ((Cover.operations D.m).both (D.left.cover33.both D.right.cover33)) ?_
  rintro L ⟨⟨m,hm⟩,⟨p,hp⟩,⟨q,hq⟩⟩
  refine ⟨⟨m,p,q⟩,?_⟩
  dsimp only [change33]
  rw [hm,hp,hq]

theorem descend33 (h : D.Valid33 unit) :
    ∃ L : Subfield k,Countable L ∧ ∃ D₀ : FoldedPacket33 L I B e J,
      D₀.change33 L.subtype=D ∧ D₀.Valid33 unit := by
  obtain ⟨L,hL,D₀,h₀⟩ := D.cover33.get
  exact ⟨L,hL,D₀,h₀,(D₀.valid_iff33 L.subtype unit).mp (h₀.symm ▸ h)⟩

theorem transport33 (h : D.Valid33 unit) (ext : Universal k K) :
    ∃ L : Subfield k,Countable L ∧ ∃ (D₀ : FoldedPacket33 L I B e J) (ι : L→+* K),
      D₀.change33 L.subtype=D ∧ D₀.Valid33 unit ∧ (D₀.change33 ι).Valid33 unit := by
  obtain ⟨L,hL,D₀,h₀,v⟩ := D.descend33 h
  obtain ⟨ι⟩ := ext L hL
  exact ⟨L,hL,D₀,ι,h₀,v,(D₀.valid_iff33 ι unit).mpr v⟩
end FoldedPacket33

/-- This common source refers to the exact two actual folded
point algebras, with all rows and their actual two cohomologies. -/
def FoldedCommon33 (J : Bool→Type) [∀ a,Fintype (J a)] (unit : Sigma J)
    (e : Bool) (b : I→P k I) (c : B→P k B) : Prop :=
  ∃ (m : Ops k (Sigma J)) (hm : FoldedMinimalRows33 (foldedSusp33 J) unit m)
    (F : Rows k I (Sigma J)) (t : FoldedTaylorRows33 b e (foldedSusp33 J) unit m F)
    (G : Rows k B (Sigma J)) (s : FoldedTaylorRows33 c e (foldedSusp33 J) unit m G),
      (∀ a,Function.Bijective (t.onClasses33 hm a)) ∧
      ∀ a,Function.Bijective (s.onClasses33 hm a)

theorem FoldedPacket33.Valid33.common33 {D : FoldedPacket33 k I B e J} (h : D.Valid33 unit) :
    FoldedCommon33 J unit e D.left.b D.right.b :=
  ⟨D.m,h.minimal,D.left.out,h.source.morphism,D.right.out,h.target.morphism,
    (h.source.morphism.quasi_iff33 h.minimal h.source.deep.clean).mpr ⟨D.left.inv,h.source.inverse⟩,
    (h.target.morphism.quasi_iff33 h.minimal h.target.deep.clean).mpr ⟨D.right.inv,h.target.inverse⟩⟩

theorem FoldedCommon33.packet33 {f : P k I} {g : P k B} {b : I→P k I} {c : B→P k B}
    (p : FoldedCommon33 J unit e b c) (sp : Splits f b) (d : HExt.Deep b)
    (sq : Splits g c) (a : HExt.Deep c) :
    ∃ D : FoldedPacket33 k I B e J,D.left.f=f ∧ D.left.b=b ∧
      D.right.f=g ∧ D.right.b=c ∧ D.Valid33 unit := by
  obtain ⟨m,hm,F,t,G,s,hF,hG⟩ := p
  obtain ⟨F',hF'⟩ := (t.quasi_iff33 hm d.clean).mp hF
  obtain ⟨G',hG'⟩ := (s.quasi_iff33 hm a.clean).mp hG
  exact ⟨⟨m,⟨f,b,F,F'⟩,⟨g,c,G,G'⟩⟩,rfl,rfl,rfl,rfl,
    hm,⟨sp,d,t,hF'⟩,⟨sq,a,s,hG'⟩⟩

#print axioms FoldedSideData33.valid_iff33
#print axioms FoldedSideData33.cover33
#print axioms FoldedPacket33.valid_iff33
#print axioms FoldedPacket33.descend33
#print axioms FoldedPacket33.transport33
#print axioms FoldedPacket33.Valid33.common33
#print axioms FoldedCommon33.packet33
end HigherReconstruction.ContactDescent.Small
