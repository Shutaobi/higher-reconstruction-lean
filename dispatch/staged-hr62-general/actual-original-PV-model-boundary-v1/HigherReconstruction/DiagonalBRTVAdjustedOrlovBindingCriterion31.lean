import HigherReconstruction.DiagonalBRTVActualNormalizedOrlovNamedBinding31
import HigherReconstruction.DiagonalBRTVOriginalOrlovSameRouteLiteralHZero31

/-! Necessary and sufficient ordinary compatibility for the already chosen
adjusted Orlov route. Endpoint matching alone is not a natural iso.
The reverse construction using the chosen route itself audits the
Lean binding type, and is not a way to identify that route as the
published canonical one. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
open HigherReconstruction.Periodic (Cat)
open Axis.MatrixBar.FirstJet
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable {A : Split k I D} {e : R ≃ₐ[k] Hyp A.potential}
variable (U : Raw A e Z K) (nz : A.potential ≠ 0)
set_option maxRecDepth 4700

def originalOrlovEntryNorm_of_coker_natural31
    (j : originalOrlovLiteralInverseH031 U nz ≅ originalLiteralProjectionFunctor31 U nz) :
    OriginalOrlovEntryNormalization31 U nz where
  η Q := j.app ⟨Q⟩
  on_cycle := by
    intro Q T x
    let H := originalLiteralProjectionFunctor31 U nz
    let f : (⟨Q⟩ : Table.OriginalHZeroObj31 (originalOrlovLiteralTable31 A.normalized.potential)) ⟶
        ⟨T⟩ := Table.degreeZero x
    let c : H.obj ⟨Q⟩ ⟶ H.obj ⟨T⟩ :=
      U.singular.coh.fromMap (M:=(Source.presentation A e).entryCok Q.down)
        (N:=(Source.presentation A e).entryCok T.down)
        ((Source.presentation A e).onLiteralClosedCoker31 x)
    have hread : H.map f = c := originalLiteralProjectionFunctor_read31 U nz x
    exact (j.hom.naturality f).trans
      (congrArg (fun v : H.obj ⟨Q⟩ ⟶ H.obj ⟨T⟩ => j.hom.app ⟨Q⟩ ≫ v) hread)

#print axioms originalOrlovEntryNorm_of_coker_natural31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw

namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
open CategoryTheory
open D5Contact.Formal.Geometry ResidueDual.Node.Chart PointRecovery.Morita
open Characteristic.K.HExt.Polar BRTV
open BRTV.Source.Raw
open Periodic
variable {I k R : Type} [Field k] [CommRing R] [Algebra k R]
  [DecidableEq I] [Fintype I] [CharZero k] [IsLocalRing R]
  {E : Equation k I R} {Y : Cat.World.{0,1} k}
  {Γ : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N], Y.O}
  (p : Models E Y Γ) (m : Morse k) (t : p.Normalization m)
set_option maxRecDepth 4700

def normalizedOrlovNamedBinding_of_coker_natural31
    (j : originalOrlovLiteralInverseH031 (p.normalized m t) (E.split_nz m) ≅
      originalLiteralProjectionFunctor31 (p.normalized m t) (E.split_nz m)) :
    NormalizedOrlovNamedBinding31 p m t := by
  let W := E.split m
  let ψ := t.comparison.forward (BRTV.Source.regular_fibre W (E.split_nz m))
  let n := originalOrlovEntryNorm_of_coker_natural31 (p.normalized m t) (E.split_nz m) j
  let read : PublishedEntryCokerReadback31 (p.normalized m t) ψ.originalHZeroEquiv31 :=
    ⟨n.η,n.on_cycle⟩
  exact normalizedOrlovNamedBinding_of_dg_eq31 p m t ψ read rfl

theorem normalizedOrlovNamedBinding_iff_coker_natural31 :
    Nonempty (NormalizedOrlovNamedBinding31 p m t) ↔
    Nonempty (originalOrlovLiteralInverseH031 (p.normalized m t) (E.split_nz m) ≅
      originalLiteralProjectionFunctor31 (p.normalized m t) (E.split_nz m)) := by
  constructor
  · rintro ⟨n⟩
    exact ⟨originalOrlovLiteralCokerIso31 (p.normalized m t) (E.split_nz m)
      (normalizedOrlovEntryNorm_of_binding31 p m t n)⟩
  · rintro ⟨j⟩
    exact ⟨normalizedOrlovNamedBinding_of_coker_natural31 p m t j⟩

#print axioms normalizedOrlovNamedBinding_of_coker_natural31
#print axioms normalizedOrlovNamedBinding_iff_coker_natural31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
end
