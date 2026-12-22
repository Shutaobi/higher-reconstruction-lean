import HigherReconstruction.DiagonalBRTVActualGammaProjectionCycleRep31
import HigherReconstruction.DiagonalEnrichedBoundaries

/-! Exact obstruction for one actual ordinary f and the same two
endpoint isomorphisms: its chosen Γ/S diagram commutes iff this
concrete degree-zero defect is a degree-minus-one boundary in the
same original S. No class equality, primitive, or scalar law is assumed. -/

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

def originalGammaProjectionDefect31 {M N : OriginalCohCat31 R}
    (eM : (𝒢).obj M ≅ (𝒬).obj M) (eN : (𝒢).obj N ≅ (𝒬).obj N) (f : M ⟶ N) :
    ((L).hom (p.includeΓ.obj (Γ M.coh.M)) (p.singular.coh.atModule N.coh)).X 0 :=
  ((L).zcomp (zero_add (0:ℤ)) (p.originalGammaEtaClosedRep31 J eN)
      (p.originalGammaProjectionClosedRep31 J f)).val -
  ((L).zcomp (zero_add (0:ℤ)) (p.originalSProjectionClosedRep31 f)
      (p.originalGammaEtaClosedRep31 J eM)).val

theorem originalGammaProjectionSquare31_iff_boundary {M N : OriginalCohCat31 R}
    (eM : (𝒢).obj M ≅ (𝒬).obj M) (eN : (𝒢).obj N ≅ (𝒬).obj N) (f : M ⟶ N) :
    ((𝒢).map f ≫ eN.hom = eM.hom ≫ (𝒬).map f) ↔
      ∃ h : ((L).hom (p.includeΓ.obj (Γ M.coh.M)) (p.singular.coh.atModule N.coh)).X (-1),
        ((L).hom (p.includeΓ.obj (Γ M.coh.M)) (p.singular.coh.atModule N.coh)).d (-1) h =
          p.originalGammaProjectionDefect31 J eM eN f := by
  let u := p.originalGammaEtaClosedRep31 J eM
  let v := p.originalGammaEtaClosedRep31 J eN
  let x := p.originalGammaProjectionClosedRep31 J f
  let y := p.originalSProjectionClosedRep31 f
  let l := (L).zcomp (zero_add (0:ℤ)) v x
  let r := (L).zcomp (zero_add (0:ℤ)) y u
  have h₁ : (𝒢).map f ≫ eN.hom = Table.degreeZero l := by
    change (L).comp (zero_add (0:ℤ)) eN.hom ((𝒢).map f) = Table.degreeZero l
    calc
      _ = (L).comp (zero_add (0:ℤ)) (Table.degreeZero v) (Table.degreeZero x) := by
        rw [show Table.degreeZero v = eN.hom from p.originalGammaEtaClosedRep31_cls J eN,
          show Table.degreeZero x = (𝒢).map f from p.originalGammaProjectionClosedRep31_cls J f]
      _ = _ := (L).comp_cls (zero_add (0:ℤ)) v x
  have h₂ : eM.hom ≫ (𝒬).map f = Table.degreeZero r := by
    change (L).comp (zero_add (0:ℤ)) ((𝒬).map f) eM.hom = Table.degreeZero r
    calc
      _ = (L).comp (zero_add (0:ℤ)) (Table.degreeZero y) (Table.degreeZero u) := by
        rw [show Table.degreeZero y = (𝒬).map f from p.originalSProjectionClosedRep31_cls f,
          show Table.degreeZero u = eM.hom from p.originalGammaEtaClosedRep31_cls J eM]
      _ = _ := (L).comp_cls (zero_add (0:ℤ)) y u
  rw [h₁,h₂]
  exact (cls_eq l r).trans
    (DiagonalEnriched.boundary_at (D:=(L).hom (p.includeΓ.obj (Γ M.coh.M))
      (p.singular.coh.atModule N.coh)) (n:=(-1:ℤ)) (l.val-r.val))

theorem originalGammaProjection_coherence_from_boundary31
    (e : ∀ M : OriginalCohCat31 R, (𝒢).obj M ≅ (𝒬).obj M)
    (h : ∀ {M N : OriginalCohCat31 R} (f : M ⟶ N),
      ∃ w : ((L).hom (p.includeΓ.obj (Γ M.coh.M)) (p.singular.coh.atModule N.coh)).X (-1),
        ((L).hom (p.includeΓ.obj (Γ M.coh.M)) (p.singular.coh.atModule N.coh)).d (-1) w =
          p.originalGammaProjectionDefect31 J (e M) (e N) f) :
    OriginalGammaProjectionCoherence31 p J where
  η := e
  square {M N} f := (p.originalGammaProjectionSquare31_iff_boundary J (e M) (e N) f).mpr (h f)

#print axioms originalGammaProjectionDefect31
#print axioms originalGammaProjectionSquare31_iff_boundary
#print axioms originalGammaProjection_coherence_from_boundary31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
end
