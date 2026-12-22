import HigherReconstruction.DiagonalBRTVMatrix
import HigherReconstruction.DiagonalBRTVAdmitShift

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Slice
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cls)
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] {p : Periodic A}
variable {U V : Probe A p}

/-- Build the actual joined object from the whole tail and the closed
off-diagonal row; its tail differential is U.obj.D, not a cellwise truncation. -/
def exactExtension (q : Ar U V 1) (hq : (H U V).d 1 q = 0) : Cones.Extension U V where
  f := q.val
  grade := q.property
  anti x := by
    have e := congrArg (fun z : Ar U V 2 => z.val x) hq
    dsimp only at e
    rw [hom_apply,twist,if_neg (by decide),sub_neg_eq_add] at e
    rw [add_comm]
    exact e

theorem exactShift (φ : k →+* A) (U : Probe A p) (n : ℤ) :
    (factors p φ).dg.Shift (U.shift n) U n := by
  let L := (factors p φ).dg
  let x : L.ZMap (U.shift n) U n := ⟨inShift U n,inShift_d U n⟩
  let y : L.ZMap U (U.shift n) (-n) := ⟨outShift U n,outShift_d U n⟩
  refine ⟨cls (L.hom _ _) _ x,cls (L.hom _ _) _ y,?_,?_⟩
  · rw [Table.comp_cls]; rfl
  · rw [Table.comp_cls]; rfl

/-- The very same degree −1 underlying identity desuspends the attaching
arrow and provides the cone homotopy, with all probe tests exact. -/
def exactTest (φ : k →+* A) (q : Ar U V 1) (hq : (H U V).d 1 q = 0) :
    (factors p φ).dg.Test (U.shift (-1)) V (exactExtension q hq).join :=
  (Regrade.down U).standard φ (exactExtension q hq)

theorem exactTest_f (φ : k →+* A) (q : Ar U V 1) (hq : (H U V).d 1 q = 0) :
    (exactTest φ q hq).f.val = op (show 1 + (-1 : ℤ) = 0 by decide) q (inShift U (-1)) := by
  apply Subtype.ext
  rfl

theorem exactTest_represents (φ : k →+* A) (q : Ar U V 1) (hq : (H U V).d 1 q = 0) :
    (exactTest φ q hq).represents := by
  intro T
  exact ConeTransport.strictIso _ ((Regrade.down U).bijective φ (exactExtension q hq) T)

#print axioms exactExtension
#print axioms exactShift
#print axioms exactTest_f
#print axioms exactTest_represents
end HigherReconstruction.PointRecovery.Morita.Slice
end
