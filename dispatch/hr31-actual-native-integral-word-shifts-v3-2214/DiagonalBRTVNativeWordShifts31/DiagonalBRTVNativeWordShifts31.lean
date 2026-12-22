import HigherReconstruction.DiagonalBRTVNativeBoundedShiftCompose31
import HigherReconstruction.DiagonalBRTVBoundedQuotientConeWordRules31
import HigherReconstruction.DiagonalBRTVBoundedQuotientNativeWordTable31
import HigherReconstruction.DiagonalBRTVAdmitShift

/-!
The whole untruncated native Word dg table has all integral shifts.
The chosen objects are literal signed bounded shifts. Both graded
identities are read from length-zero words; membership in K is not
needed to construct these shifts.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh PointRecovery.Morita
open DiagonalClasses (cls)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop)
local notation "T" => nativeWordTable31 k K

theorem nativeWord_m_zeroWords31 {A B C : BoundedCoh R} {p q n : ℤ} (e : q+p=n)
    (g : Homogeneous B C q) (f : Homogeneous A B p) :
    (T).m e (zeroWord k K g) (zeroWord k K f) =
      zeroWord k K (regrade ((add_comm p q).trans e) (compose g f)) :=
  (nativeWordTableM31_apply k K e (zeroWord k K g) (zeroWord k K f)).trans
    (coneWordComp31_zeroWords k K ((add_comm p q).trans e) g f)

theorem nativeWordShift_actual31 (A : BoundedCoh R) (n : ℤ) :
    (T).Shift (nativeShift31 A n) A n := by
  let B := nativeShift31 A n
  let u : (T).ZMap B A n :=
    ⟨zeroWord k K (nativeShiftOut31 A n), LinearMap.mem_ker.mpr (by
      change wordD31 k K n (zeroWord k K (nativeShiftOut31 A n)) = 0
      rw [zeroWord31_d, nativeShiftOut31_closed]
      exact zeroWord31_zero k K)⟩
  let v : (T).ZMap A B (-n) :=
    ⟨zeroWord k K (nativeShiftIn31 A n), LinearMap.mem_ker.mpr (by
      change wordD31 k K (-n) (zeroWord k K (nativeShiftIn31 A n)) = 0
      rw [zeroWord31_d, nativeShiftIn31_closed]
      exact zeroWord31_zero k K)⟩
  refine ⟨cls ((T).hom B A) n u, cls ((T).hom A B) (-n) v, ?_, ?_⟩
  · have he : (T).m (neg_add_cancel n) v.val u.val = (T).id B := by
      change (T).m (neg_add_cancel n) (zeroWord k K (nativeShiftIn31 A n))
        (zeroWord k K (nativeShiftOut31 A n)) = zeroWord k K (idHom B)
      rw [nativeWord_m_zeroWords31]
      exact congrArg (zeroWord k K) (nativeShiftIn_after_Out31 A n)
    exact ((T).comp_cls (neg_add_cancel n) v u).trans
      (congrArg (cls ((T).hom B B) 0) (Subtype.ext he))
  · have he : (T).m (add_neg_cancel n) u.val v.val = (T).id A := by
      change (T).m (add_neg_cancel n) (zeroWord k K (nativeShiftOut31 A n))
        (zeroWord k K (nativeShiftIn31 A n)) = zeroWord k K (idHom A)
      rw [nativeWord_m_zeroWords31]
      exact congrArg (zeroWord k K) (nativeShiftOut_after_In31 A n)
    exact ((T).comp_cls (add_neg_cancel n) u v).trans
      (congrArg (cls ((T).hom A A) 0) (Subtype.ext he))

theorem nativeWordShifts_actual31 : (T).Shifts := fun A n =>
  ⟨nativeShift31 A n,nativeWordShift_actual31 k K A n⟩

#print axioms nativeWord_m_zeroWords31
#print axioms nativeWordShift_actual31
#print axioms nativeWordShifts_actual31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
