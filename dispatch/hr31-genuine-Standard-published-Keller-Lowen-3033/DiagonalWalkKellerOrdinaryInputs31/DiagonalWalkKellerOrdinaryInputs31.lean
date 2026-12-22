import HigherReconstruction.DiagonalWalkActualStandard31
import HigherReconstruction.DiagonalWalkActualKellerNamedGraph31
import HigherReconstruction.DiagonalWalkLiteralKellerMarkedTensor31
import HigherReconstruction.DiagonalBRTVFramedThickHull31

/-! Supply precisely the existing native Standard's Keller parameters
from the named published ordinary-tensor restrictions. The transport
uses the verified same-map normalization; the marked generation is
the original literal framed Hull rather than a replacement thick model. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Hoch
open DiagonalTower DiagonalDGA FormalDiagonalHessian Table.Walk
universe u v w
variable {k : Type u} [Field k]
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 156000

structure OrdinaryKellerGraphLaw31 (k : Type u) [Field k] : Prop where
  right : ∀ {C D : Category.{u,max u v,w} k} (F : C.dg.Embedding D.dg),
    LiteralKellerOrdinaryGraphRight31 F
  left : ∀ {C D : Category.{u,max u v,w} k} (F : QuasiEquivalence C D),
    LiteralKellerOrdinaryGraphLeft31 F

def OrdinaryKellerGraphLaw31.toActual (J : OrdinaryKellerGraphLaw31.{u,v,w} k) :
    LiteralKellerSameSize31.{u,v,w} k where
  right {_C _D} F r := (J.right F).toActual r
  left {_C _D} F r := (J.left F).toActual r

def LiteralKellerOrdinaryAcrossRight31 (k : Type u) [Field k] : Prop :=
  ∀ {C : Category.{u,max u v,0} k} {D : Category.{u,max u v,w} k}
    (F : C.dg.Embedding D.dg), LiteralKellerOrdinaryGraphRight31 F

def LiteralKellerOrdinaryAcrossRight31.toActual (J : LiteralKellerOrdinaryAcrossRight31.{u,v,w} k) :
    LiteralKellerAcrossRight31.{u,v,w} k := by
  intro C D F r
  exact (J F).toActual r

def LiteralKellerOrdinarySplitGeneration31.toActualStandard
    (J : LiteralKellerOrdinarySplitGeneration31.{u,v} k) : LiteralKellerDense31.{u,v} k := by
  intro A _ p φ K U F q h r
  apply J.toActual F q _ r
  intro X
  have e : F.obj ()=(⟨K,Cones.Thick.start⟩ : (framed φ (Cones.Thick φ K)).Obj) :=
    Subtype.ext h
  rw [e]
  exact Slice.framed_thick_generated_inside31 φ K X

#print axioms OrdinaryKellerGraphLaw31.toActual
#print axioms LiteralKellerOrdinaryAcrossRight31.toActual
#print axioms LiteralKellerOrdinarySplitGeneration31.toActualStandard
end HigherReconstruction.PointRecovery.Morita.Hoch
end
