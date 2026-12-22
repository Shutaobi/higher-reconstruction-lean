import HigherReconstruction.DiagonalBRTVDetectCone
import HigherReconstruction.DiagonalBRTVHull
import HigherReconstruction.DiagonalBRTVImageCone

/-! Detect vanishing on a thick generator, without size restrictions on objects.
The right module need not be representable. In particular this applies to
the defect of a genuine dg functor, computed as a cone of right modules. -/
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


def large (L : Table.{0,0,w} k O) : Source.{0,0,w} k where
  Obj := O
  arrows := L.hom
  unit := L.id
  mul _ _ f g := L.m rfl f g

namespace Wide
variable (D : ModuleR (large L))

def act (e : p+q=n) : (D.c Y).X p →ₗ[k] (L.hom X Y).X q →ₗ[k] (D.c X).X n :=
  (D.act (X:=X) (Y:=Y) p q n e).flip

theorem unity (u : (D.c X).X p) : act D (add_zero p) u (L.id X) = u :=
  D.unital X p u

theorem assoc (e : p+q=n) (h : n+t=a) (m : q+t=b) (z : p+b=a)
    (u : (D.c Z).X p) (g : (L.hom Y Z).X q) (f : (L.hom X Y).X t) :
    act D h (act D e u g) f = act D z u (L.m m g f) := by
  subst m
  subst e
  subst h
  exact D.assoc (X:=X) (Y:=Y) (Z:=Z) p q t u g f

theorem deriv (e : p+q=n) (u : (D.c Y).X p) (g : (L.hom X Y).X q) :
    (D.c X).d n (act D e u g) =
      act D (shifted e) ((D.c Y).d p u) g +
        twist p (act D (show p+(q+1)=n+1 by omega) u ((L.hom X Y).d q g)) := by
  subst n
  exact D.leibniz (X:=X) (Y:=Y) p q u g

theorem closed (e : p+q=n) (u : cycles (D.c Y) p) (g : L.ZMap X Y q) :
    (D.c X).d n (act D e u.val g.val) = 0 := by
  rw [deriv,show (D.c Y).d p u.val = 0 from u.property,
    show (L.hom X Y).d q g.val = 0 from g.property,map_zero,LinearMap.zero_apply,
    map_zero,twist_zero,zero_add]

theorem left (e : p+q=n) {u : (D.c Y).X p} (hu : u ∈ boundaries (D.c Y) p)
    (g : L.ZMap X Y q) : act D e u g.val ∈ boundaries (D.c X) n := by
  obtain ⟨i,rfl⟩ : ∃ i : ℤ, p=i+1 := ⟨p-1,by omega⟩
  obtain ⟨rfl⟩ : i+q+1=n := by omega
  obtain ⟨u,rfl⟩ := (boundary_at _).mp hu
  apply (boundary_at _).mpr
  refine ⟨act D rfl u g.val,?_⟩
  rw [deriv,show (L.hom X Y).d q g.val = 0 from g.property,map_zero,twist_zero,add_zero]

theorem right (e : p+q=n) (u : cycles (D.c Y) p)
    {g : (L.hom X Y).X q} (hg : g ∈ boundaries (L.hom X Y) q) :
    act D e u.val g ∈ boundaries (D.c X) n := by
  obtain ⟨i,rfl⟩ : ∃ i : ℤ, q=i+1 := ⟨q-1,by omega⟩
  obtain ⟨rfl⟩ : p+i+1=n := by omega
  obtain ⟨g,rfl⟩ := (boundary_at _).mp hg
  apply (boundary_at _).mpr
  refine ⟨twist p (act D rfl u.val g),?_⟩
  rw [twist_map,deriv,show (D.c Y).d p u.val = 0 from u.property,
    map_zero,LinearMap.zero_apply,zero_add]
  unfold twist
  split <;> simp

theorem retract (e : L.GrSplit X Y p) (h : Acyclic (D.c Y)) : Acyclic (D.c X) := by
  obtain ⟨x,y,r⟩ := e
  obtain ⟨x,rfl⟩ := (exacts _ _).mkQ_surjective x
  obtain ⟨y,rfl⟩ := (exacts _ _).mkQ_surjective y
  rw [Table.comp_cls,Table.ident,cls_eq] at r
  intro j z dz
  let u : cycles (D.c X) (j+1) := ⟨z,dz⟩
  have r₁ := right D (add_zero (j+1)) u r
  have r₂ := left D (show j+1 + -p + p = j+1 by omega)
    (Table.Detection.boundary h _ (closed D rfl u y)) x
  change act D (add_zero (j+1)) u.val
    (L.m (neg_add_cancel p) y.val x.val - L.id X) ∈ boundaries (D.c X) (j+1) at r₁
  rw [map_sub,unity] at r₁
  rw [assoc D rfl _ (neg_add_cancel p) (add_zero (j+1))] at r₂
  exact (boundary_at _).mp (by
    have r₃ := Submodule.sub_mem _ r₂ r₁
    rwa [sub_sub_cancel] at r₃)

#print axioms deriv
#print axioms closed
#print axioms left
#print axioms right
#print axioms retract
end Wide
end HigherReconstruction.PointRecovery.Morita.DGRight
end

/-! The obstruction for a cone is killed in the actual right module;
a representing target for that module is never chosen. -/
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


namespace Wide
variable (D : ModuleR (large L)) (c : L.Test X Y Z)

def obstruction (u : cycles (D.c Z) (n+1)) (j : (D.c Y).X n) : (D.c X).X n :=
  act D (show n+1+ -1=n by omega) u.val c.h -
    twist (n+1) (act D (add_zero n) j c.f.val)

theorem d_obstruction (u : cycles (D.c Z) (n+1)) (j : (D.c Y).X n)
    (dj : (D.c Y).d n j = act D (add_zero (n+1)) u.val c.i.val) :
    (D.c X).d n (obstruction D c u j) = 0 := by
  rw [obstruction,map_sub,twist_map,deriv,deriv,
    show (D.c Z).d (n+1) u.val = 0 from u.property,
    show (L.hom X Y).d 0 c.f.val = 0 from c.f.property,
    map_zero,LinearMap.zero_apply,zero_add,map_zero,twist_zero,add_zero,c.dh,dj,
    assoc D (add_zero (n+1)) (add_zero (n+1)) (zero_add 0) (add_zero (n+1))]
  exact sub_self _

theorem factor (u : cycles (D.c Z) (n+1)) (j : (D.c Y).X n)
    (dj : (D.c Y).d n j = act D (add_zero (n+1)) u.val c.i.val)
    (b : (L.hom Z Y).X 0) (a : (L.hom Z X).X 1)
    (db : (show (L.hom Z Y).X 1 from (L.hom Z Y).d 0 b) + L.m (zero_add 1) c.f.val a = 0) :
    act D (add_zero (n+1)) u.val (L.m (zero_add 0) c.i.val b +
      L.m (show -1+(1:ℤ)=0 by decide) c.h a) =
    (D.c Z).d n (act D (add_zero n) j b) + act D rfl (obstruction D c u j) a := by
  rw [map_add,deriv,dj,obstruction,map_sub,LinearMap.sub_apply,twist_map,
    DiagonalDual.twist_apply,assoc D (add_zero (n+1)) (add_zero (n+1)) (zero_add 0)
      (add_zero (n+1)),assoc D (show n+1+ -1=n by omega) rfl
      (show -1+(1:ℤ)=0 by decide) (add_zero (n+1)),
    assoc D (add_zero n) rfl (zero_add 1) rfl,twist_succ]
  have d : (L.hom Z Y).d 0 b = -L.m (zero_add (0+1)) c.f.val a :=
    eq_neg_of_add_eq_zero_left db
  rw [d,map_neg]
  have aux {U : Type} [AddCommGroup U] (x y t : U) :
      x+y = x+twist n (-t)+(y- -twist n t) := by
    unfold twist
    split <;> abel
  exact aux _ _ (act D rfl j (L.m (zero_add 1) c.f.val a))

theorem cone (hc : c.represents) (hx : Acyclic (D.c X)) (hy : Acyclic (D.c Y)) :
    Acyclic (D.c Z) := by
  intro n z hz
  let u : cycles (D.c Z) (n+1) := ⟨z,hz⟩
  obtain ⟨b,a,db,da,q,e⟩ := c.id_pair hc
  obtain ⟨j,dj⟩ := hy n _ (closed D (add_zero (n+1)) u c.i)
  have o := Table.Detection.boundary hx _ (d_obstruction D c u j dj)
  change ∃ w, (D.c Z).d n w = u.val
  apply (boundary_at _).mp
  rw [← unity D u.val,← e,map_add,factor D c u j dj b a db]
  refine Submodule.add_mem _ (Submodule.add_mem _ ((boundary_at _).mpr ⟨_,rfl⟩)
    (left D rfl o (show L.ZMap Z X 1 from ⟨a,da⟩))) (right D _ u ?_)
  exact (boundary_at (n:=(-1)) _).mpr ⟨q,rfl⟩

/-- One object controls the defect on its entire thick closure.
This works for Type 1 enhancements and Type 0 Hom complexes. -/
theorem propagate (h : Acyclic (D.c G)) (g : L.Hull G Z) : Acyclic (D.c Z) := by
  induction g with
  | base => exact h
  | summand e _ ih => exact retract D e ih
  | cone e _ _ ih jh =>
      obtain ⟨t,ht⟩ := e
      exact cone D t ht ih jh

#print axioms d_obstruction
#print axioms factor
#print axioms cone
#print axioms propagate
end Wide
end HigherReconstruction.PointRecovery.Morita.DGRight
end

/-! A dg functor on a one-object-generated source is quasi-fully faithful
as soon as its rows with that source object are quasi-isomorphisms.
Its image lies in the hull of the same marked object. -/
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


structure Map (L : Table.{0,0,w} k O) (M : Table.{0,0,w'} k V) where
  obj : O → V
  f : ∀ i j, Chain (L.hom i j) (M.hom (obj i) (obj j))
  unit : ∀ i, (f i i).app 0 (L.id i) = M.id (obj i)
  prod : ∀ {i j l : O} {p q n : ℤ} (e : p+q=n)
    (x : (L.hom j l).X p) (y : (L.hom i j).X q),
    (f i l).app n (L.m e x y) = M.m e ((f j l).app p x) ((f i j).app q y)

namespace Map
variable (F : Map L M)

def ofEmb (E : L.Embedding M) : Map L M :=
  ⟨E.obj,E.arrow.f,E.arrow.one,E.arrow.mul⟩

def join {W : Type*} {N : Table.{0,0,_} k W} (R : Map M N) : Map L N where
  obj := R.obj ∘ F.obj
  f i j := (R.f (F.obj i) (F.obj j)).comp (F.f i j)
  unit i := (congrArg ((R.f (F.obj i) (F.obj i)).app 0) (F.unit i)).trans (R.unit _)
  prod {a b c p q n} e x y :=
    (congrArg ((R.f (F.obj a) (F.obj c)).app n) (F.prod e x y)).trans
      (R.prod e ((F.f b c).app p x) ((F.f a b).app q y))

def restrict (z : V) : ModuleR (large L) where
  c i := M.hom (F.obj i) z
  act {i j} p q _ e := (M.m (a:=F.obj i) (b:=F.obj j) (c:=z) e).flip.comp ((F.f i j).app q)
  unital i n x := by
    change M.m (add_zero n) x ((F.f i i).app 0 (L.id i)) = x
    rw [F.unit]
    exact (M.unit x).2
  assoc {i j l} n q r x g f := by
    change M.m rfl (M.m rfl x ((F.f j l).app q g)) ((F.f i j).app r f) =
      M.m (add_assoc n q r).symm x ((F.f i l).app (q+r) (L.m rfl g f))
    rw [F.prod,M.assoc]
  leibniz {i j} n q x f := by
    change (M.hom (F.obj i) z).d (n+q) (M.m rfl x ((F.f i j).app q f)) =
      M.m (shifted (rfl : n+q=n+q)) ((M.hom (F.obj j) z).d n x) ((F.f i j).app q f) +
      twist n (M.m (show n+(q+1)=n+q+1 by omega) x ((F.f i j).app (q+1) ((L.hom i j).d q f)))
    rw [M.leibniz,(F.f i j).comm]

def compare (Y : O) :
    Natural ((ofEmb (show L.Embedding L from ⟨id,Table.identity L⟩)).restrict Y)
      (F.restrict (F.obj Y)) where
  atObj i := F.f i Y
  natural _ _ _ e g x := F.prod e x g

theorem extend (h : ∀ y, Quasi (F.f G y)) (u : L.Hull G X) (y : O) : Quasi (F.f X y) :=
  quasi_of_acyclic _ (Wide.propagate (coneOf (F.compare y)) (acyclic_cone _ (h y)) u)

def fully (h : ∀ y, Quasi (F.f G y)) (u : ∀ z, L.Hull G z) : L.Embedding M where
  obj := F.obj
  arrow := ⟨F.f,F.unit,F.prod,fun x => F.extend h (u x)⟩

#print axioms join
#print axioms restrict
#print axioms compare
#print axioms extend
#print axioms fully
end Map

variable {V' : Type w} {N : Table.{0,0,w} k V'}

/-- The ambient cone may be larger than the tested category.
Surjectivity at the image of Z suffices to retract it. -/
theorem enters (F : L.Embedding N) (c : N.Cones) (h : L.Hull G Z) :
    N.Hull (F.obj G) (F.obj Z) := by
  induction h with
  | base => exact .base
  | @summand X Y i e _ ih =>
    exact .summand (n:=i) ((F.arrow.graded X Y i).mp e) ih
  | @cone X Y Z e _ _ ih jh =>
    obtain ⟨u,hu⟩ := e
    let v := u.push F.arrow
    let t : N.Test (F.obj X) (F.obj Y) (F.obj Z) := ⟨v.f,v.i,v.h,v.dh⟩
    have qt : Quasi (t.check (F.obj Z)) := ((u.push_iff F.arrow).mpr hu) Z
    obtain ⟨W,d,ed,hd⟩ := c _ _ t.f
    obtain ⟨a,ha⟩ := d.compare t ed.symm hd
    obtain ⟨b,hb⟩ := (onH_bij _ (ha _ qt) 0).surjective (N.ident (F.obj Z))
    rw [Table.postH] at hb
    exact .summand (n:=0) ⟨b,Table.degreeZero a,hb⟩ (.cone ⟨d,hd⟩ ih jh)

#print axioms enters
end HigherReconstruction.PointRecovery.Morita.DGRight
end
