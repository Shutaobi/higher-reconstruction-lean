import HigherReconstruction.DiagonalSelectedTwWideImage
import HigherReconstruction.DiagonalEnhancementLeibniz
import HigherReconstruction.HHBarCharUpperCover
/-! Enriched pullback along a family of closed comparison arrows.
Compatibility with each comparison is witnessed by a homotopy. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.DGRight
open DiagonalRight DiagonalTower DiagonalWeights DiagonalEnriched DiagonalTriangle
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
open Table (Test)
open Table (d₁)
universe w w'
variable {k : Type} [Field k] {O : Type w} {V : Type w'} {L : Table.{0,0,w} k O}
    {M : Table.{0,0,w'} k V} {X Y Z G : O} {p q n t a b : ℤ}
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 7800


namespace Bridge
variable (F : Map L M) (J : O → V) (η : ∀ i, M.ZMap (F.obj i) (J i) 0)


def edge (x y : O) :=
  Characteristic.Upper.Bridge.box ((Table.post (F.obj x) (η y)).comp (F.f x y)) (Table.pre (J y) (η x))

abbrev Rows (F : Map L M) (J : O → V) (x y : O) (n : ℤ) :=
  Characteristic.Upper.Bridge.Box (L.hom x y) (M.hom (J x) (J y)) (M.hom (F.obj x) (J y)) n

def id (x : O) : Rows F J x x 0 := (L.id x,M.id (J x),0)

theorem id_closed (x : O) : (edge F J η x x).d 0 (id F J x) = 0 := by
  refine Prod.ext (L.closed _) (Prod.ext (M.closed _) ?_)
  change Characteristic.Upper.Bridge.up (M.hom (F.obj x) (J x)) 0
      (M.m (zero_add 0) (η x).val ((F.f x x).app 0 (L.id x)) -
        M.m (add_zero 0) (M.id (J x)) (η x).val -
          atD (M.hom (F.obj x) (J x)) (0-1) 0 (by omega) 0) = 0
  rw [F.unit,(M.unit (η x).val).2,(M.unit (η x).val).1,sub_self,map_zero,sub_zero,map_zero]

def product (e : p+q=n) (x : Rows F J Y Z p) (y : Rows F J X Y q) :
    Rows F J X Z n :=
  (L.m e x.1 y.1,M.m e x.2.1 y.2.1,
    M.m (show p-1+q=n-1 by omega) x.2.2 ((F.f X Y).app q y.1)
      + twist p (M.m (show p+(q-1)=n-1 by omega) x.2.1 y.2.2))

def mul (e : p+q=n) :
    Rows F J Y Z p →ₗ[k] Rows F J X Y q →ₗ[k] Rows F J X Z n where
  toFun u := {
    toFun v := product F J e u v
    map_add' v w := by
      unfold product twist
      split <;> simp only [Prod.fst_add,Prod.snd_add,map_add,Prod.mk_add_mk,neg_add]
        <;> congr 2 <;> abel
    map_smul' c v := by
      unfold product twist
      split <;> simp only [Prod.smul_fst,Prod.smul_snd,map_smul,RingHom.id_apply,
        Prod.smul_mk,smul_add,smul_neg] }
  map_add' u v := by
    apply LinearMap.ext
    intro z
    change product F J e (u+v) z = product F J e u z + product F J e v z
    simp only [product,Prod.fst_add,Prod.snd_add,map_add,LinearMap.add_apply,Prod.mk_add_mk]
    unfold twist
    split <;> congr 2 <;> abel
  map_smul' c u := by
    apply LinearMap.ext
    intro z
    change product F J e (c • u) z = c • product F J e u z
    simp only [product,Prod.smul_fst,Prod.smul_snd,map_smul,LinearMap.smul_apply,
      Prod.smul_mk,smul_add]
    unfold twist
    split <;> first | rfl | rw [smul_neg]

def pushed (x : Rows F J X Y p) : Table.Stitch.Box M F.obj J X Y p :=
  ((F.f X Y).app p x.1,x.2)

theorem pushed_id (x : O) :
    pushed F J (id F J x) = Table.Stitch.one M F.obj J x :=
  Prod.ext (F.unit x) rfl

theorem pushed_mul (e : p+q=n) (x : Rows F J Y Z p) (y : Rows F J X Y q) :
    pushed F J (product F J e x y) =
      Table.Stitch.prod e (pushed F J x) (pushed F J y) :=
  Prod.ext (F.prod e x.1 y.1) rfl

theorem separate (x y : Rows F J X Y p) (h : x.1 = y.1)
    (r : pushed F J x = pushed F J y) : x=y := by
  have q := congrArg Prod.snd r
  exact Prod.ext h q

theorem unit (x : Rows F J X Y p) :
    product F J (zero_add p) (id F J Y) x = x ∧
      product F J (add_zero p) x (id F J X) = x := by
  have q := Table.Stitch.unital (pushed F J x)
  constructor
  · refine separate F J _ _ (L.unit x.1).1 ?_
    rw [pushed_mul,pushed_id,q.1]
  · refine separate F J _ _ (L.unit x.1).2 ?_
    rw [pushed_mul,pushed_id,q.2]

theorem assoc (e : p+q=n) (h : n+t=a)
    (x : Rows F J Z G p) (y : Rows F J Y Z q) (z : Rows F J X Y t) :
    product F J h (product F J e x y) z =
      product F J (show p+(q+t)=a by omega) x (product F J rfl y z) := by
  refine separate F J _ _ (L.assoc e h x.1 y.1 z.1) ?_
  rw [pushed_mul,pushed_mul,pushed_mul,pushed_mul]
  exact Table.Stitch.assoc e h _ _ _

#print axioms id_closed
#print axioms mul
#print axioms pushed_mul
#print axioms unit
#print axioms assoc
end Bridge
end HigherReconstruction.PointRecovery.Morita.DGRight
end

