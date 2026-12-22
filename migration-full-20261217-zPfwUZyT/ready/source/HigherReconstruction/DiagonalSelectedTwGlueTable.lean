import HigherReconstruction.DiagonalSelectedTwGlueProduct
/-! Leibniz on the actual homotopy slot. -/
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


def diff {i j : O} (n : ℤ) (z : Rows F J i j n) :
    (M.hom (F.obj i) (J j)).X n :=
  M.m (zero_add n) (η j).val ((F.f i j).app n z.1) -
    M.m (add_zero n) z.2.1 (η i).val -
      atD (M.hom (F.obj i) (J j)) (n-1) n (by omega) z.2.2

theorem diff_at (x : Rows F J X Y p) :
    ((edge F J η X Y).d p x).2.2 = Table.Stitch.move _ (show p=p+1-1 by omega) (diff F J η p x) := rfl

theorem d_fst (x : Rows F J X Y p) :
    ((edge F J η X Y).d p x).1 = (L.hom X Y).d p x.1 := rfl

theorem d_snd (x : Rows F J X Y p) :
    ((edge F J η X Y).d p x).2.1 = (M.hom (J X) (J Y)).d p x.2.1 := rfl

theorem diff_product (e : p+q=n) (x : Rows F J Y Z p) (y : Rows F J X Y q) :
    diff F J η n (product F J e x y) =
      M.m e (diff F J η p x) ((F.f X Y).app q y.1) +
      twist (p+1) (M.m (show p+1+(q-1)=n by omega)
        ((M.hom (J Y) (J Z)).d p x.2.1) y.2.2) +
      twist p (M.m (show p-1+(q+1)=n by omega) x.2.2
        ((F.f X Y).app (q+1) ((L.hom X Y).d q y.1)) +
        twist p (M.m e x.2.1 (diff F J η q y))) := by
  dsimp only [diff,product]
  rw [F.prod,map_add,twist_map,
    Table.Stitch.d_at M _ (show p-1+1=p by omega) rfl _ x.2.2 ((F.f X Y).app q y.1),
    Table.Stitch.d_at M _ rfl (show q-1+1=q by omega) _ x.2.1 y.2.2]
  simp only [map_sub,LinearMap.sub_apply]
  rw [← M.reassoc (zero_add p) e e (zero_add n) (η Z).val
      ((F.f Y Z).app p x.1) ((F.f X Y).app q y.1),
    M.reassoc e (add_zero n) (add_zero q) e x.2.1 y.2.1 (η X).val,
    M.reassoc (add_zero p) e (zero_add q) e x.2.1 (η Y).val ((F.f X Y).app q y.1),
    Characteristic.Upper.minus_sign,twist_succ,Table.Stitch.at_self,
    Table.Stitch.at_self,(F.f X Y).comm]
  unfold twist
  split <;> abel

theorem components (x y : Rows F J X Y p) (u : ℤ) :
    (x + twist u y).1 = x.1 + twist u y.1 ∧
    (x + twist u y).2.1 = x.2.1 + twist u y.2.1 ∧
    (x + twist u y).2.2 = x.2.2 + twist u y.2.2 := by
  unfold twist
  split <;> exact ⟨rfl,rfl,rfl⟩

theorem leibniz (e : p+q=n) (x : Rows F J Y Z p) (y : Rows F J X Y q) :
    (edge F J η X Z).d n (product F J e x y) =
      product F J (shifted e) ((edge F J η Y Z).d p x) y +
        twist p (product F J (show p+(q+1)=n+1 by omega) x ((edge F J η X Y).d q y)) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [(components F J _ _ _).1]
    exact L.leibniz e x.1 y.1
  · rw [(components F J _ _ _).2.1]
    exact M.leibniz e x.2.1 y.2.1
  · rw [(components F J _ _ _).2.2,diff_at,diff_product]
    dsimp only [product]
    rw [diff_at,diff_at,d_snd,d_fst,
      Table.Stitch.move_left M (show p=p+1-1 by omega) e _
        (diff F J η p x) ((F.f X Y).app q y.1),
      Table.Stitch.move_right M (show q=q+1-1 by omega) e _ x.2.1 (diff F J η q y)]
    simp only [map_add,twist_map,Table.Stitch.move_apply]

#print axioms diff_at
#print axioms diff_product
#print axioms leibniz

def tab : Table.{0,0,w} k O where
  hom := edge F J η
  id i := id F J i
  m e := mul F J e
  closed := id_closed F J η
  unit x := unit F J x
  assoc e h x y z := assoc F J e h x y z
  leibniz e x y := leibniz F J η e x y

def left (q : ∀ x y, Quasi (Table.pre (J y) (η x))) :
    (tab F J η).Arrow L where
  f _ _ := Characteristic.Upper.Bridge.fst _ _
  one _ := rfl
  mul _ _ _ := rfl
  quasi i j := (Characteristic.Upper.Bridge.cover_fst _ _ (q i j)).quasi

def right (q : ∀ x y, Quasi ((Table.post (F.obj x) (η y)).comp (F.f x y))) :
    (tab F J η).Embedding M where
  obj := J
  arrow := {
    f _ _ := Characteristic.Upper.Bridge.snd _ _
    one _ := rfl
    mul _ _ _ := rfl
    quasi i j := (Characteristic.Upper.Bridge.cover_snd _ _ (q i j)).quasi }

#print axioms tab
#print axioms left
#print axioms right
end Bridge
end HigherReconstruction.PointRecovery.Morita.DGRight
end

