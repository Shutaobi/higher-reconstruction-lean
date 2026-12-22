import HigherReconstruction.DiagonalBRTVNativeFibreFreeLiftCurvature31
import HigherReconstruction.DiagonalBRTVLiteralKFreeCone31
import Mathlib.Tactic.Abel

/-! The actual bounded projective two-slot P complex associated to
the lifted R differential. Its d² is zero by the original Cartier
division and the coherence of the same T. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian BoundedCoh KoszulBounded31
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable {A : BoundedCoh R} (e : NativeBoundedFreeFrames31 A)
set_option maxRecDepth 4300

def nativeFreeLiftPlainP31 : BoundedCoh (P k I) where
  cochain := {
    X := nativeBoundedFreeLiftTerm31 (k:=k) (I:=I) e
    d := fun _ => 0
    dd := fun _ _ => rfl }
  finiteTerm _ := inferInstance
  lower := A.lower
  upper := A.upper
  outside i h := by
    have hi := (e i).rank_subsingleton (A.outside i h)
    change Subsingleton (Fin (e i).rank → P k I)
    rw [hi]
    exact ⟨fun _ _ => funext fun j => Fin.elim0 j⟩

local notation "V" => nativeBoundedFreeLiftTerm31 (k:=k) (I:=I) e

abbrev nativeFreeLiftPairTerm31 (i : ℤ) := V i × V (i+1)

def nativeFreeLiftPairD31 (i : ℤ) :
    nativeFreeLiftPairTerm31 (k:=k) (I:=I) e i →ₗ[P k I]
      nativeFreeLiftPairTerm31 (k:=k) (I:=I) e (i+1) :=
  (((nativeFreeLiftD31 s e i).comp (LinearMap.fst _ _ _)) + F • LinearMap.snd _ _ _).prod
    (-((nativeFreeLiftT31 s e i).comp (LinearMap.fst _ _ _)) -
      (nativeFreeLiftD31 s e (i+1)).comp (LinearMap.snd _ _ _))

theorem nativeFreeLiftPairD_read31 (i : ℤ) (x : nativeFreeLiftPairTerm31 (k:=k) (I:=I) e i) :
    nativeFreeLiftPairD31 s e i x =
      (nativeFreeLiftD31 s e i x.1 + F • x.2,
        -nativeFreeLiftT31 s e i x.1 - nativeFreeLiftD31 s e (i+1) x.2) := rfl

theorem nativeFreeLiftPairD_sq31 [IsDomain (P k I)] (hF : F ≠ 0)
    (i : ℤ) (x : nativeFreeLiftPairTerm31 (k:=k) (I:=I) e i) :
    nativeFreeLiftPairD31 s e (i+1) (nativeFreeLiftPairD31 s e i x) = 0 := by
  rw [nativeFreeLiftPairD_read31 s e i,nativeFreeLiftPairD_read31 s e (i+1)]
  apply Prod.ext
  · change nativeFreeLiftD31 s e (i+1) (nativeFreeLiftD31 s e i x.1 + F • x.2) +
      F • (-nativeFreeLiftT31 s e i x.1 - nativeFreeLiftD31 s e (i+1) x.2) = 0
    rw [map_add,map_smul,smul_sub,smul_neg,← nativeFreeLiftT_smul31 s e i x.1]
    abel
  · change -nativeFreeLiftT31 s e (i+1) (nativeFreeLiftD31 s e i x.1 + F • x.2) -
      nativeFreeLiftD31 s e ((i+1)+1) (-nativeFreeLiftT31 s e i x.1 - nativeFreeLiftD31 s e (i+1) x.2) = 0
    rw [map_add,map_smul,map_sub,map_neg,← nativeFreeLiftT_smul31 s e (i+1) x.2,
      nativeFreeLiftDT31 s e hF i x.1]
    abel

def nativeFreeLiftPairedBase31 [IsDomain (P k I)] (hF : F ≠ 0) : BoundedCoh (P k I) :=
  let C := literalKFreeConeBase31 F (nativeFreeLiftPlainP31 (k:=k) (I:=I) e)
  { cochain := {
      X := nativeFreeLiftPairTerm31 (k:=k) (I:=I) e
      d := nativeFreeLiftPairD31 s e
      dd := nativeFreeLiftPairD_sq31 s e hF }
    finiteTerm := C.finiteTerm
    lower := C.lower
    upper := C.upper
    outside := C.outside }

theorem nativeFreeLiftD_cast31 {i j : ℤ} (h : i=j) (x : V i) :
    nativeFreeLiftD31 s e j (castComponent (nativeFreeLiftPlainP31 (k:=k) (I:=I) e) h x) =
      castComponent (nativeFreeLiftPlainP31 (k:=k) (I:=I) e)
        (congrArg (fun n : ℤ => n+1) h) (nativeFreeLiftD31 s e i x) := by
  cases h
  rfl

#print axioms nativeFreeLiftPlainP31
#print axioms nativeFreeLiftPairD_sq31
#print axioms nativeFreeLiftPairedBase31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
