import HigherReconstruction.DiagonalBRTVOriginalPrintedSameOrlovCoker31

/-! Keep the exact literal printed projector separately from the two
independently testable generator readings.  First compute the square
abstractly using functoriality, then specialize only once. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
open HigherReconstruction.Periodic (Cat)
open Axis.MatrixBar.FirstJet
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {J : Type v} [Fintype J] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable {A : Split k I J} {e : R ≃ₐ[k] Hyp A.potential}
variable (U : Raw A e Z K) (nz : A.potential ≠ 0)
set_option maxRecDepth 4700

private theorem squareAtComposite31 {C D : Type*} [Category C] [Category D]
    {F G : C ⥤ D} (j : F ⟶ G) {X₁ X₂ X₃ : C} (p : X₁ ⟶ X₂) (i : X₂ ⟶ X₃) :
    F.map (p ≫ i) ≫ j.app X₃ = j.app X₁ ≫ (G.map p ≫ G.map i) :=
  (j.naturality (p ≫ i)).trans
    (congrArg (fun a : G.obj X₁ ⟶ G.obj X₃ => j.app X₁ ≫ a) (G.map_comp p i))

theorem frozenPrintedSameOrlov_projector31 (N : OriginalOrlovEntryNormalization31 U nz) :
    let F := originalOrlovLiteralInverseH031 U nz
    let H := originalLiteralProjectionFunctor31 U nz
    let j := originalOrlovLiteralCokerIso31 U nz N
    let i := frozenPrintedOrlovLiteralInc31 A
    let p := frozenPrintedOrlovLiteralRet31 A
    F.map (p ≫ i) ≫ j.hom.app (frozenPrintedOrlovWholeObj31 A) =
      j.hom.app (frozenPrintedOrlovWholeObj31 A) ≫ (H.map p ≫ H.map i) :=
  squareAtComposite31 (originalOrlovLiteralCokerIso31 U nz N).hom
    (X₁:=frozenPrintedOrlovWholeObj31 A) (X₂:=frozenPrintedOrlovPartObj31 A)
    (X₃:=frozenPrintedOrlovWholeObj31 A)
    (frozenPrintedOrlovLiteralRet31 A) (frozenPrintedOrlovLiteralInc31 A)

#print axioms frozenPrintedSameOrlov_projector31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
