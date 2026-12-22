import HigherReconstruction.DiagonalBRTVBoundedQuotientWordCochain31
import HigherReconstruction.DiagonalBRTVBoundedQuotientNativeWordTable31
import HigherReconstruction.DiagonalBRTVBoundedQuotientConeWordRules31

/-!
Read the length-zero summand in the actual finite native word table.
Its differential is the actual signed bounded differential and its
products are the actual regraded ordinary compositions.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh PointRecovery.Morita
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B C : BoundedCoh R}
local notation "T" => nativeWordTable31 k K

def nativeZeroRead31 (q : ℤ) : Word k K A B q →ₗ[k] (block k K A 0 B q : Type (u+1)) :=
  DirectSum.component k ℕ (fun n => (block k K A n B q : Type (u+1))) 0

theorem nativeZeroRead_in31 (q : ℤ) (x : (block k K A 0 B q : Type (u+1))) :
    nativeZeroRead31 k K q (wordIn k K 0 q x) = x :=
  DirectSum.component.lof_self k _ _

theorem nativeZeroIn_injective31 (q : ℤ) : Function.Injective (wordIn k K (A:=A) (B:=B) 0 q) :=
  (show Function.LeftInverse (nativeZeroRead31 k K q) (wordIn k K 0 q) from
    nativeZeroRead_in31 k K q).injective

def nativeZeroMul31 {p q n : ℤ} (e : p+q=n) :
    (block k K B 0 C p : Type (u+1)) →ₗ[k] (block k K A 0 B q : Type (u+1)) →ₗ[k]
      (block k K A 0 C n : Type (u+1)) := by
  let ip := wordIn k K (A:=B) (B:=C) 0 p
  let iq := wordIn k K (A:=A) (B:=B) 0 q
  let m := (T).m (a:=A) (b:=B) (c:=C) e
  let pr := nativeZeroRead31 k K (A:=A) (B:=C) n
  exact {
    toFun := fun y => pr.comp ((m (ip y)).comp iq)
    map_add' := by
      intro a b
      apply LinearMap.ext
      intro x
      change pr (m (ip (a+b)) (iq x)) = pr (m (ip a) (iq x)) + pr (m (ip b) (iq x))
      rw [map_add ip,map_add m,LinearMap.add_apply,map_add pr]
    map_smul' := by
      intro t y
      apply LinearMap.ext
      intro x
      change pr (m (ip (t • y)) (iq x)) = t • pr (m (ip y) (iq x))
      rw [map_smul ip,map_smul m,LinearMap.smul_apply,map_smul pr] }

theorem nativeZeroMul_read31 {p q n : ℤ} (e : p+q=n)
    (g : Homogeneous B C p) (f : Homogeneous A B q) :
    nativeZeroMul31 k K e (ULift.up g) (ULift.up f) =
      ULift.up (regrade ((add_comm q p).trans e) (compose g f)) := by
  change nativeZeroRead31 k K n ((T).m e (zeroWord k K g) (zeroWord k K f)) = _
  rw [show (T).m e (zeroWord k K g) (zeroWord k K f) =
      coneWordComp31 k K ((add_comm q p).trans e) (zeroWord k K g) (zeroWord k K f) from
    nativeWordTableM31_apply k K e (zeroWord k K g) (zeroWord k K f),coneWordComp31_zeroWords]
  exact nativeZeroRead_in31 k K n _

theorem nativeZeroMul_in31 {p q n : ℤ} (e : p+q=n)
    (y : (block k K B 0 C p : Type (u+1))) (x : (block k K A 0 B q : Type (u+1))) :
    wordIn k K 0 n (nativeZeroMul31 k K e y x) =
      (T).m e (wordIn k K 0 p y) (wordIn k K 0 q x) := by
  cases y with
  | up g =>
    cases x with
    | up f =>
      rw [nativeZeroMul_read31]
      change zeroWord k K (regrade ((add_comm q p).trans e) (compose g f)) =
        (T).m e (zeroWord k K g) (zeroWord k K f)
      exact (coneWordComp31_zeroWords k K ((add_comm q p).trans e) g f).symm.trans
        (nativeWordTableM31_apply k K e (zeroWord k K g) (zeroWord k K f)).symm

#print axioms nativeZeroRead_in31
#print axioms nativeZeroIn_injective31
#print axioms nativeZeroMul_read31
#print axioms nativeZeroMul_in31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
