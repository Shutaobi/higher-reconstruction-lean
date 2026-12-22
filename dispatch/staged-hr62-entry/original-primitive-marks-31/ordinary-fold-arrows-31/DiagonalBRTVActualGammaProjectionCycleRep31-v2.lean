import HigherReconstruction.DiagonalBRTVActualGammaProjectionCoherence31
import HigherReconstruction.DiagonalClassProduct

/-! Closed representatives of the two existing maps, not replacement
morphisms in a different quotient. The Γ representative is obtained
from the actual J.map by zeroClass and the actual embedding. -/

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
open CategoryTheory
open D5Contact.Formal.Geometry ResidueDual.Node.Chart PointRecovery.Morita
open Characteristic.K.HExt.Polar BRTV
open HigherReconstruction.Periodic (Cat)
open FiniteQuotient
open DiagonalClasses (cls cls_eq pick cls_pick onCycles)
variable {I k R : Type} [Field k] [CommRing R] [Algebra k R]
  [Fintype I] {E : Equation k I R} {Y : Cat.World.{0,1} k}
  {Γ : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N], Y.O}
  (p : Models E Y Γ) (J : ExactImage R Y.G Γ)
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000
private abbrev gammaComparisonTable31 (q : Models E Y Γ) := q.singular.model.dg
local notation "L" => gammaComparisonTable31 p
local notation "𝒢" => originalGammaInSing31 p J
local notation "𝒬" => originalSProjection31 p

def originalGammaProjectionClosedRep31 {M N : OriginalCohCat31 R} (f : M ⟶ N) :
    (L).ZMap (p.includeΓ.obj (Γ M.coh.M)) (p.includeΓ.obj (Γ N.coh.M)) 0 :=
  onCycles (p.includeΓ.arrow.f (Γ M.coh.M) (Γ N.coh.M)) 0
    (pick (Y.enhancement.dg.hom (Γ M.coh.M) (Γ N.coh.M)) 0
      (J.originalGammaHZeroClass31 (M:=M) (N:=N) f))

theorem originalGammaProjectionClosedRep31_cls {M N : OriginalCohCat31 R} (f : M ⟶ N) :
    Table.degreeZero (p.originalGammaProjectionClosedRep31 J f) = (𝒢).map f := by
  let x := J.originalGammaHZeroClass31 (M:=M) (N:=N) f
  let z : Y.enhancement.dg.ZMap (Γ M.coh.M) (Γ N.coh.M) 0 :=
    pick (Y.enhancement.dg.hom (Γ M.coh.M) (Γ N.coh.M)) 0 x
  have hz : Table.degreeZero z = x := cls_pick x
  exact (p.includeΓ.originalHZeroFunctor31_cycle z).symm.trans
    (congrArg (p.includeΓ.mapH (Γ M.coh.M) (Γ N.coh.M)) hz)

def originalSProjectionClosedRep31 {M N : OriginalCohCat31 R} (f : M ⟶ N) :
    (L).ZMap (p.singular.coh.atModule M.coh) (p.singular.coh.atModule N.coh) 0 :=
  pick ((L).hom (p.singular.coh.atModule M.coh) (p.singular.coh.atModule N.coh)) 0
    (p.singular.coh.fromMap (M:=M.coh) (N:=N.coh) f)

theorem originalSProjectionClosedRep31_cls {M N : OriginalCohCat31 R} (f : M ⟶ N) :
    Table.degreeZero (p.originalSProjectionClosedRep31 f) = (𝒬).map f :=
  cls_pick (p.singular.coh.fromMap (M:=M.coh) (N:=N.coh) f)

def originalGammaEtaClosedRep31 {M : OriginalCohCat31 R} (e : (𝒢).obj M ≅ (𝒬).obj M) :
    (L).ZMap (p.includeΓ.obj (Γ M.coh.M)) (p.singular.coh.atModule M.coh) 0 :=
  pick ((L).hom (p.includeΓ.obj (Γ M.coh.M)) (p.singular.coh.atModule M.coh)) 0 e.hom

theorem originalGammaEtaClosedRep31_cls {M : OriginalCohCat31 R} (e : (𝒢).obj M ≅ (𝒬).obj M) :
    Table.degreeZero (p.originalGammaEtaClosedRep31 J e) = e.hom :=
  cls_pick e.hom

#print axioms originalGammaProjectionClosedRep31
#print axioms originalGammaProjectionClosedRep31_cls
#print axioms originalSProjectionClosedRep31_cls
#print axioms originalGammaEtaClosedRep31_cls
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
end
