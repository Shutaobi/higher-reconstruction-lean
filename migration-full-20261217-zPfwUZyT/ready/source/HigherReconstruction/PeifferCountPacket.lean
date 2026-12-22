import HigherReconstruction.PeifferCountDiagram
/-! # One field for the potential, splitting, operations, two comparisons and inverses
A packet is on the two specific residual point algebras; not a model of
arbitrary Morita descent or of intermediate dg algebras in a zigzag. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open Characteristic.K Characteristic.K.Axis.Residual Characteristic.K.Axis.Hyper
open scoped Classical
universe u v w z
variable {k : Type u} {K : Type v} [Field k] [Field K] {I : Type w} [Fintype I]
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3600
variable {J : ℤ → Type} {e : Bool} {B : Type z} [Fintype B]

structure Packet (k I B : Type*) [Field k] [Fintype I] [Fintype B] (e : Bool)
    (J : ℤ → Type) where
  m : Ops k (Sigma J)
  left : SideData k I e J
  right : SideData k B e J

namespace Packet
variable (D : Packet k I B e J)

def change (ι : k →+* K) : Packet K I B e J :=
  ⟨ops ι D.m,D.left.change ι,D.right.change ι⟩

variable [∀ n, Fintype (J n)]
structure Valid : Prop where
  minimal : Minimal (susp J) D.m
  source : D.left.Valid D.m
  target : D.right.Valid D.m

theorem valid_iff (ι : k →+* K) : (D.change ι).Valid ↔ D.Valid := by
  constructor
  · intro h
    exact ⟨(minimal_iff ι _ _).mp h.minimal,(D.left.valid_iff ι).mp h.source,
      (D.right.valid_iff ι).mp h.target⟩
  · intro h
    exact ⟨(minimal_iff ι _ _).mpr h.minimal,(D.left.valid_iff ι).mpr h.source,
      (D.right.valid_iff ι).mpr h.target⟩

theorem cover : Cover (fun L : Subfield k => ∃ D₀ : Packet L I B e J,
    D₀.change L.subtype = D) := by
  refine Cover.imp ((Cover.operations D.m).both (D.left.cover.both D.right.cover)) ?_
  rintro L ⟨⟨m,hm⟩,⟨p,hp⟩,⟨q,hq⟩⟩
  refine ⟨⟨m,p,q⟩,?_⟩
  dsimp only [change]
  rw [hm,hp,hq]

theorem descend (h : D.Valid) : ∃ L : Subfield k, Countable L ∧
    ∃ D₀ : Packet L I B e J, D₀.change L.subtype = D ∧ D₀.Valid := by
  obtain ⟨L,hL,D₀,h₀⟩ := D.cover.get
  exact ⟨L,hL,D₀,h₀,(D₀.valid_iff L.subtype).mp (h₀.symm ▸ h)⟩

theorem transport (h : D.Valid) (ext : Universal k K) :
    ∃ L : Subfield k, Countable L ∧ ∃ (D₀ : Packet L I B e J) (ι : L →+* K),
      D₀.change L.subtype = D ∧ D₀.Valid ∧ (D₀.change ι).Valid := by
  obtain ⟨L,hL,D₀,a,v⟩ := D.descend h
  obtain ⟨ι⟩ := ext L hL
  exact ⟨L,hL,D₀,ι,a,v,(D₀.valid_iff ι).mpr v⟩

#print axioms descend
#print axioms transport
end Packet

variable [∀ n, Fintype (J n)]
/-- A common minimal source with closed, cohomologically bijective Taylor
arrows. This predicate mentions neither a countable field nor contact. -/
def Common (J : ℤ → Type) [∀ n, Fintype (J n)] (e : Bool)
    (b : I → P k I) (c : B → P k B) : Prop :=
  ∃ (m : Ops k (Sigma J)) (hm : Minimal (susp J) m),
    HasMap e b m hm ∧ HasMap e c m hm

theorem Packet.Valid.common {D : Packet k I B e J} (h : D.Valid) :
    Common J e D.left.b D.right.b :=
  ⟨D.m,h.minimal,h.source.quasi h.minimal,h.target.quasi h.minimal⟩

theorem Common.packet {f : P k I} {g : P k B} {b : I → P k I} {c : B → P k B}
    (p : Common J e b c) (sp : Splits f b) (d : HExt.Deep b)
    (sq : Splits g c) (a : HExt.Deep c) :
    ∃ D : Packet k I B e J, D.left.f = f ∧ D.left.b = b ∧
      D.right.f = g ∧ D.right.b = c ∧ D.Valid := by
  obtain ⟨m,hm,t,s⟩ := p
  obtain ⟨x,xf,xb,hx⟩ := t.make sp d hm
  obtain ⟨y,yg,yc,hy⟩ := s.make sq a hm
  exact ⟨⟨m,x,y⟩,xf,xb,yg,yc,hm,hx,hy⟩

#print axioms Common.packet
#print axioms Packet.Valid.common

end HigherReconstruction.ContactDescent.Small

