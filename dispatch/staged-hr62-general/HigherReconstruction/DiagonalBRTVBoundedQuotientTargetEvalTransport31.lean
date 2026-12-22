import HigherReconstruction.DiagonalBRTVBoundedQuotientTargetEval31
import HigherReconstruction.DiagonalBRTVBoundedQuotientNativeWordTable31
import HigherReconstruction.DiagonalBRTVNativeWordPositiveGeneratorAtLayer31

/-! Exact target evaluation after the original native degree casts and
the verified actual positive-generator decomposition. No comparison
to an unspecified target is postulated. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh
open PointRecovery.Morita (Table)
universe u v w
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {O : Type w}
variable {T : Table.{u,v,w} k O} {obj : BoundedCoh R → O}
variable (G : WordTargetGen31 k K T obj)
set_option maxHeartbeats 900000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

theorem wordTargetEval_transport31 {A B : BoundedCoh R} {p q : ℤ} (e : p=q)
    (z : Word k K A B p) :
    wordTargetEval31 k K G A B q (concatWordTransport31 k K e z) =
      cast (congrArg (T.hom (obj A) (obj B)).X e) (wordTargetEval31 k K G A B p z) := by
  cases e
  rfl

theorem wordTargetEval_nativeM_transport31 {A B C : BoundedCoh R} {p q n : ℤ}
    (e : p+q=n) (x : Word k K B C p) (y : Word k K A B q) :
    wordTargetEval31 k K G A C n (nativeWordTableM31 k K e x y) =
      cast (congrArg (T.hom (obj A) (obj C)).X ((add_comm q p).trans e))
        (wordTargetEval31 k K G A C (q+p) (concatWord31 k K q p x y)) := by
  rw [nativeWordTableM31_apply]
  exact wordTargetEval_transport31 k K G ((add_comm q p).trans e) (concatWord31 k K q p x y)

theorem wordTargetEval_at_actual_layer31 {A B : BoundedCoh R}
    (n : ℕ) (q : ℤ) (i : OneIdx K) (g : Homogeneous i.1.val B (q+1-i.2))
    (v : (block k K A n i.1.val i.2 : Type (u+1))) :
    wordTargetEval31 k K G A B q
      (concatWordTransport31 k K (A:=A) (B:=B) (show (i.2+(-1))+(q+1-i.2)=q by omega)
        (concatWord31 k K (A:=A) (B:=i.1.val) (C:=B) (i.2+(-1)) (q+1-i.2)
          (zeroWord k K g)
          (concatWord31 k K (A:=A) (B:=i.1.val) (C:=i.1.val) i.2 (-1)
            (epsilonWord31 k K i.1.val i.1.property) (wordIn k K n i.2 v)))) =
      T.m (a:=obj A) (b:=obj i.1.val) (c:=obj B)
        (show (q+1-i.2)+(i.2-1) = q by omega) (G.onZero i.1.val B (q+1-i.2) (ULift.up g))
        (T.m (a:=obj A) (b:=obj i.1.val) (c:=obj i.1.val)
          (show (-1:ℤ)+i.2 = i.2-1 by omega) (G.eps i.1.val i.1.property)
          (wordTargetEval31 k K G A i.1.val i.2 (wordIn k K n i.2 v))) := by
  rw [nativeWordPositiveGenerator31_at_layer k K n q i g v]
  exact wordTargetEval31_layerIn k K G A B n q i g v

#print axioms wordTargetEval_transport31
#print axioms wordTargetEval_nativeM_transport31
#print axioms wordTargetEval_at_actual_layer31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
