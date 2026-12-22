import HigherReconstruction.DiagonalBRTVActualFrobeniusPositiveSuspensionFunctor31
import HigherReconstruction.DiagonalBRTVLiteralChosenPositiveSuspensionBetaNatural21

/-! The exact signed beta square in the actual stable-MCM category,
now using the verified positive suspension functor rather than just
a representative of its arrow. All source/target rows and the literal
closed map are the same as in the pointwise checked square. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita PointRecovery.Morita.Z2
open HigherReconstruction.FiniteQuotient.Recognition.Periodic
open _root_.HigherReconstruction.PeifferBar.Adjoined.Modifying.AllCM

universe u
private abbrev literalPositiveFunctorNaturalTable21 {k I : Type u} [Field k] (F : P k I) :
    Table.{u,u,u+1} k (Z2.Label F) := (Z2.literal (algebraMap k (P k I)) F).dg

variable {k I R : Type} [Field k] [Fintype I] [CommRing R] [IsLocalRing R] [Algebra k R]
    {F : P k I} (s : Fibre k R F) {Q T : Z2.Label F}
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalChosenPositiveSuspensionBeta_functorNaturalOnClosed21
    (aAff : Affine F) {d : ℕ} (hcard : Fintype.card I = d+1) (hBase : Depth.AtLeast R R d)
    (a : (literalPositiveFunctorNaturalTable21 F).ZMap Q T 0) :
    let A := literalEntryCokerStableCMObject21 k s aAff d hBase Q
    let B := literalEntryCokerStableCMObject21 k s aAff d hBase T
    let SQ := literalEntryCokerStableCMObject21 k s aAff d hBase (literalSignedSuspendLabel21 Q)
    let ST := literalEntryCokerStableCMObject21 k s aAff d hBase (literalSignedSuspendLabel21 T)
    let E := actualOrdinaryStableCMPositiveSuspensionRow31 s aAff hcard hBase A
    let H := actualOrdinaryStableCMPositiveSuspensionRow31 s aAff hcard hBase B
    letI := actualOrdinaryStableCMCategory31 R d
    let G := actualOrdinaryStableCMPositiveSuspensionFunctor31 s aAff hcard hBase
    ∀ (u : E.J.val.M →ₗ[R] H.J.val.M) (v : E.S.val.M →ₗ[R] H.S.val.M)
      (vQ : E.J.val.M →ₗ[R] (s.literalShiftFreeCoh31 Q.down).M)
      (vT : H.J.val.M →ₗ[R] (s.literalShiftFreeCoh31 T.down).M)
      (βQ : E.S.val.M →ₗ[R] SQ.val.M) (βT : H.S.val.M →ₗ[R] ST.val.M),
      (∀ x, u (E.row.i x) = H.row.i (s.onLiteralClosedCoker31 a x)) →
      (∀ y, v (E.row.p y) = H.row.p (u y)) →
      (∀ x, vQ (E.row.i x) = literalShiftInclR31 s Q.down x) →
      (∀ x, vT (H.row.i x) = literalShiftInclR31 s T.down x) →
      (∀ y, βQ (E.row.p y) = literalSignedShiftQuotientR21 s Q.down (vQ y)) →
      (∀ y, βT (H.row.p y) = literalSignedShiftQuotientR21 s T.down (vT y)) →
    G.map (actualOrdinaryStableCMClass31 R d (U:=A) (V:=B) (s.onLiteralClosedCoker31 a)) ≫
       actualOrdinaryStableCMClass31 R d (U:=H.S) (V:=ST) βT =
    actualOrdinaryStableCMClass31 R d (U:=E.S) (V:=SQ) βQ ≫
       actualOrdinaryStableCMClass31 R d (U:=SQ) (V:=ST)
         (s.onLiteralClosedCoker31 (literalSignedSuspendClosedMap21 (algebraMap k (P k I)) a)) :=
  fun u v vQ vT βQ βT hu hv hjQ hjT hqQ hqT => by
    let A := literalEntryCokerStableCMObject21 k s aAff d hBase Q
    let B := literalEntryCokerStableCMObject21 k s aAff d hBase T
    let SQ := literalEntryCokerStableCMObject21 k s aAff d hBase (literalSignedSuspendLabel21 Q)
    let ST := literalEntryCokerStableCMObject21 k s aAff d hBase (literalSignedSuspendLabel21 T)
    let E := actualOrdinaryStableCMPositiveSuspensionRow31 s aAff hcard hBase A
    let H := actualOrdinaryStableCMPositiveSuspensionRow31 s aAff hcard hBase B
    letI := actualOrdinaryStableCMCategory31 R d
    let G := actualOrdinaryStableCMPositiveSuspensionFunctor31 s aAff hcard hBase
    let f : A.val.M →ₗ[R] B.val.M := s.onLiteralClosedCoker31 a
    let fS : SQ.val.M →ₗ[R] ST.val.M :=
      s.onLiteralClosedCoker31 (literalSignedSuspendClosedMap21 (algebraMap k (P k I)) a)
    let bQ : E.S ⟶ SQ := actualOrdinaryStableCMClass31 R d (U:=E.S) (V:=SQ) βQ
    let bT : H.S ⟶ ST := actualOrdinaryStableCMClass31 R d (U:=H.S) (V:=ST) βT
    let v₀ : E.S ⟶ H.S := actualOrdinaryStableCMClass31 R d (U:=E.S) (V:=H.S) v
    let f₀ : A ⟶ B := actualOrdinaryStableCMClass31 R d (U:=A) (V:=B) f
    let f₁ : SQ ⟶ ST := actualOrdinaryStableCMClass31 R d (U:=SQ) (V:=ST) fS
    have hmap : G.map f₀ = v₀ :=
      actualOrdinaryStableCMPositiveSuspension_map_of_lift31 s aAff hcard hBase f u v hu hv
    have hsign :
        actualOrdinaryStableCMClass31 R d (U:=E.S) (V:=ST) (βT.comp v) =
        actualOrdinaryStableCMClass31 R d (U:=E.S) (V:=ST) (fS.comp βQ) :=
      literalChosenPositiveSuspensionBeta_naturalOnClosed21 s aAff hBase a E H u v hu hv
        vQ vT βQ βT hjQ hjT hqQ hqT
    change G.map f₀ ≫ bT = bQ ≫ f₁
    calc
      _ = v₀ ≫ bT := congrArg (fun z : E.S ⟶ H.S => z ≫ bT) hmap
      _ = actualOrdinaryStableCMClass31 R d (U:=E.S) (V:=ST) (βT.comp v) :=
        actualOrdinaryStableCMClass_comp31 R d (U:=E.S) (V:=H.S) (W:=ST) v βT
      _ = actualOrdinaryStableCMClass31 R d (U:=E.S) (V:=ST) (fS.comp βQ) := hsign
      _ = _ := (actualOrdinaryStableCMClass_comp31 R d (U:=E.S) (V:=SQ) (W:=ST) βQ fS).symm

#print axioms literalChosenPositiveSuspensionBeta_functorNaturalOnClosed21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
