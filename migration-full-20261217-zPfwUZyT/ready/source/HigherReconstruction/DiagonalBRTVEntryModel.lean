import HigherReconstruction.DiagonalBRTVLiteral
import HigherReconstruction.DiagonalGraphSingleton
import HigherReconstruction.DiagonalBRTVKaroubi
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
universe z
variable {J : Type z}



namespace Z2
open DiagonalRect LaurentEvaluateOne
variable {A : Type v} [CommRing A] {p : Periodic A}
    {U V W : Probe A p} {r m : ℤ}
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 150000

variable {f : A} {X Y Z : Probe A (AddMonoidAlgebra.single 1 f)}

variable (φ : k →+* A)

def entryMap (f : A) : (Slice.factors (AddMonoidAlgebra.single 1 f) φ).dg.Embedding
    (literal φ f).dg :=
  Table.Embedding.combine (includeFree φ f)
    (show (modelCat φ f).dg.Embedding (literal φ f).dg from ⟨id,(chart φ f).forward⟩)

theorem entry_onto (q : Label f) : ∃ X, (entryMap φ f).obj X = q := by
  rcases q with ⟨q⟩
  exact ⟨q.realize,congrArg ULift.up q.left⟩

theorem entry_dense (q : Label f) :
    ∃ x, (literal φ f).dg.Split q ((entryMap φ f).obj x) := by
  obtain ⟨x,rfl⟩ := entry_onto φ q
  exact ⟨x,Table.GrSplit.self _ _⟩

theorem entry_closed (h : Table.Karoubi.closed (Slice.factors (AddMonoidAlgebra.single 1 f) φ).dg) :
    Table.Karoubi.closed (literal φ f).dg := by
  intro q
  obtain ⟨x,rfl⟩ := entry_onto φ q
  intro e he
  obtain ⟨y,i,p,hi,hp⟩ := Table.Karoubi.split_lift (entryMap φ f) h x e he
  exact ⟨(entryMap φ f).obj y,i,p,hi,hp⟩

#print axioms entryMap
#print axioms entry_onto
#print axioms entry_closed
end Z2
end HigherReconstruction.PointRecovery.Morita
end
