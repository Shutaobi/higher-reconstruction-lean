import HigherReconstruction.DiagonalBRTVFoldClosedCokerArrow31
import HigherReconstruction.DiagonalBRTVCoh

/-! The same strict Fold cokernel arrow after restriction to the literal
hypersurface-fibre action. Identity, composition, and retract use the
same fixed cokernels, without changing the underlying object. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalOrdinary DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
open PointRecovery PointRecovery.Morita Characteristic.Upper
universe u
variable {k I R : Type u} [Field k] [Fintype I] [DecidableEq I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable {X Y Z : Probe (P k I) (curvature F)}

def foldClosedCokerMap31 (f : Ar X Y 0) (hf : (H X Y).d 0 f = 0) :
    (s.cokernel X).M →ₗ[R] (s.cokernel Y).M :=
  s.descendMap (Fold.killed X) (Fold.killed Y) (Fold.closedArCok31 f hf)

omit [Fintype I] [DecidableEq I] in
theorem foldClosedCokerMap31_mk (f : Ar X Y 0) (hf : (H X Y).d 0 f = 0) (x : X.obj.part 0) :
    foldClosedCokerMap31 s f hf ((LinearMap.range (Fold.d₁ X)).mkQ x) =
      (LinearMap.range (Fold.d₁ Y)).mkQ (Fold.closedArPart31 f 0 x) := rfl

omit [Fintype I] [DecidableEq I] in
theorem foldClosedCokerMap31_id (X : Probe (P k I) (curvature F)) :
    foldClosedCokerMap31 s (idP X) (idP_closed X) =
      (LinearMap.id : (s.cokernel X).M →ₗ[R] (s.cokernel X).M) := by
  apply LinearMap.ext
  intro x
  exact LinearMap.congr_fun (Fold.closedArCok31_id X) x

omit [Fintype I] [DecidableEq I] in
theorem foldClosedCokerMap31_comp (g : Ar Y Z 0) (f : Ar X Y 0)
    (hg : (H Y Z).d 0 g = 0) (hf : (H X Y).d 0 f = 0) :
    foldClosedCokerMap31 s (op (zero_add (0:ℤ)) g f)
        (Piece.closed_product g f hg hf (zero_add (0:ℤ))) =
      (foldClosedCokerMap31 s g hg).comp (foldClosedCokerMap31 s f hf) := by
  apply LinearMap.ext
  intro x
  exact LinearMap.congr_fun (Fold.closedArCok31_comp g f hg hf) x

omit [Fintype I] [DecidableEq I] in
theorem foldClosedCokerMap31_retract (T : Retract X Y) :
    (foldClosedCokerMap31 s T.out T.do').comp (foldClosedCokerMap31 s T.inn T.di) =
      (LinearMap.id : (s.cokernel X).M →ₗ[R] (s.cokernel X).M) := by
  have h : (⟨op (zero_add (0:ℤ)) T.out T.inn,
      Piece.closed_product T.out T.inn T.do' T.di (zero_add (0:ℤ))⟩ :
      {f : Ar X X 0 // (H X X).d 0 f = 0}) = ⟨idP X,idP_closed X⟩ := Subtype.ext T.back
  exact (foldClosedCokerMap31_comp s T.out T.inn T.do' T.di).symm.trans
    ((congrArg (fun a : {f : Ar X X 0 // (H X X).d 0 f=0} =>
      foldClosedCokerMap31 s a.val a.property) h).trans (foldClosedCokerMap31_id s X))

#print axioms foldClosedCokerMap31
#print axioms foldClosedCokerMap31_mk
#print axioms foldClosedCokerMap31_id
#print axioms foldClosedCokerMap31_comp
#print axioms foldClosedCokerMap31_retract
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
