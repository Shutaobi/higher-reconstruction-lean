import HigherReconstruction.DiagonalEnhancementHom
import HigherReconstruction.HHBarCharUpperCover
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
namespace Table
universe a b c
variable {T : Type a} {J : Type b} {K : Type c}
    {L : Table.{u,v,w} k S} {M : Table.{u,v,a} k T}
    {U V W Z : S} {q t l : ℤ}

namespace Stitch
variable {X Y : J → S} {a b c d : J}

/- Multi-label variant of HHBarCharUpperProduct: both boundaries now
   run in an arbitrary dg table and the two families need not coincide. -/
abbrev Box (L : Table.{u,v,w} k S) (X Y : J → S) (a b : J) (n : ℤ) :=
  Bridge.Box (L.hom (X a) (X b)) (L.hom (Y a) (Y b)) (L.hom (X a) (Y b)) n


def prod (e : i+j=n) : Box L X Y b c i →ₗ[k] Box L X Y a b j →ₗ[k] Box L X Y a c n where
  toFun x := {
    toFun y := (L.m e x.1 y.1, L.m e x.2.1 y.2.1,
      L.m (show i-1+j=n-1 by omega) x.2.2 y.1 +
      twist i (L.m (show i+(j-1)=n-1 by omega) x.2.1 y.2.2))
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


def one (L : Table.{u,v,w} k S) (X Y : J → S) (a : J) : Box L X Y a a 0 :=
  (L.id (X a),L.id (Y a),0)

theorem block (e : i+j=n) (x : Box L X Y b c i) (y : Box L X Y a b j) :
    (prod e x y).2.2 = L.m (show i-1+j=n-1 by omega) x.2.2 y.1 +
      twist i (L.m (show i+(j-1)=n-1 by omega) x.2.1 y.2.2) := rfl

theorem unital (x : Box L X Y a b i) :
    prod (zero_add i) (one L X Y b) x = x ∧ prod (add_zero i) x (one L X Y a) = x := by
  constructor
  · refine Prod.ext (L.unit x.1).1 (Prod.ext (L.unit x.2.1).1 ?_)
    rw [block,one]
    simp only [map_zero,LinearMap.zero_apply,zero_add]
    exact (L.unit x.2.2).1
  · refine Prod.ext (L.unit x.1).2 (Prod.ext (L.unit x.2.1).2 ?_)
    rw [block,one]
    simp only [map_zero,twist_zero,add_zero]
    exact (L.unit x.2.2).2

theorem fst (e : i+j=n) (x : Box L X Y b c i) (y : Box L X Y a b j) :
    (prod e x y).1 = L.m e x.1 y.1 := rfl

theorem snd (e : i+j=n) (x : Box L X Y b c i) (y : Box L X Y a b j) :
    (prod e x y).2.1 = L.m e x.2.1 y.2.1 := rfl

#print axioms prod
#print axioms unital
end Stitch
end Table
end HigherReconstruction.PointRecovery.Morita
end
