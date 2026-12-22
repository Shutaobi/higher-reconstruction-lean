import HigherReconstruction.HHBarCharUpperCover

noncomputable section
namespace HigherReconstruction
open DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalRect DiagonalEnriched
universe u v
variable {A : Type u} [CommRing A] {p : Periodic A}
  {U V W Z : Probe A p} {i j n q t l : ℤ}
set_option maxHeartbeats 480000

namespace Characteristic.Upper

/-! Matrices on the cone Y ⊕ X[1] of a closed f : X → Y.
A triple (a,b,h) of degree i means the upper triangular matrix
[b, (−1)^(i+1)h ; 0, (−1)^i a]. The twist on the off-diagonal
entry makes the differential on h equal to f a − b f − d h. -/

abbrev T (U V : Probe A p) (i : ℤ) :=
  Bridge.Box (H U U) (H V V) (H U V) i

def prod (e : i+j=n) : T U V i →ₗ[A] T U V j →ₗ[A] T U V n where
  toFun x := {
    toFun y := (op e x.1 y.1, op e x.2.1 y.2.1,
      op (show i-1+j=n-1 by omega) x.2.2 y.1 +
      twist i (op (show i+(j-1)=n-1 by omega) x.2.1 y.2.2))
    map_add' y z := by
      unfold twist
      split <;> simp only [Prod.fst_add,Prod.snd_add,map_add,Prod.mk_add_mk,neg_add]
        <;> congr 2 <;> abel
    map_smul' a y := by
      unfold twist
      split <;> simp only [Prod.smul_fst,Prod.smul_snd,map_smul,RingHom.id_apply,Prod.smul_mk,
        smul_add,smul_neg] }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    simp only [LinearMap.coe_mk,AddHom.coe_mk,Prod.fst_add,Prod.snd_add,map_add,
      LinearMap.add_apply,Prod.mk_add_mk]
    unfold twist
    split <;> congr 2 <;> abel
  map_smul' a x := by
    apply LinearMap.ext
    intro z
    simp only [LinearMap.coe_mk,AddHom.coe_mk,Prod.smul_fst,Prod.smul_snd,map_smul,
      RingHom.id_apply,LinearMap.smul_apply,Prod.smul_mk,smul_add]
    unfold twist
    split <;> first | rfl | rw [smul_neg]

def unit (U V : Probe A p) : T U V 0 := (idP U,idP V,0)

theorem unital (x : T U V i) :
    prod (zero_add i) (unit U V) x = x ∧ prod (add_zero i) x (unit U V) = x := by
  constructor
  · refine Prod.ext rfl (Prod.ext rfl ?_)
    change op _ (0 : Ar U V (0-1)) x.1 + twist 0 (op _ (idP V) x.2.2) = x.2.2
    rw [map_zero,LinearMap.zero_apply,zero_add]
    rfl
  · refine Prod.ext rfl (Prod.ext rfl ?_)
    change op _ x.2.2 (idP U) + twist i (op _ x.2.1 (0 : Ar U V (0-1))) = x.2.2
    rw [map_zero,twist_zero,add_zero]
    rfl

theorem block (e : i+j=n) (x : T U V i) (y : T U V j) (v : U.space) :
    (prod e x y).2.2.val v =
      x.2.2.val (y.1.val v) + twist i (x.2.1.val (y.2.2.val v)) := by
  change (op (show i-1+j=n-1 by omega) x.2.2 y.1 +
    twist i (op (show i+(j-1)=n-1 by omega) x.2.1 y.2.2)).val v = _
  unfold twist
  split <;> rfl

theorem assoc (e : i+j=n) (d : n+q=t) (x : T U V i) (y : T U V j) (z : T U V q) :
    prod d (prod e x y) z = prod (show i+(j+q)=t by omega) x (prod rfl y z) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  rw [block,block,block,block,map_add,twist_map]
  subst n
  rw [twist_sum]
  unfold twist
  split <;> split <;> simp only [neg_add,neg_neg,add_assoc] <;> rfl

#print axioms unital
#print axioms assoc


end Characteristic.Upper
end HigherReconstruction
