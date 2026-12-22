import HigherReconstruction.DiagonalSelectedTwAdjust

/-! Genuine descent through a merely *represented* cone. A chosen lift
of the identity produces probe-wise representatives of morphisms into
the cone, without requiring the cone itself to be a strict graded sum.
All equalities below are cochain equalities, with explicit primitives. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Suffix
open DiagonalTower DiagonalWeights DiagonalEnriched DiagonalTriangle
open scoped Classical
universe u v w
variable {k : Type u} [Field k] {D : Type w} {L : Table.{u,v,w} k D}
    {X V Z T : D}
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 5000

abbrev dpos (D : Cochain.{u,v} k) (a : D.X 0) : D.X 1 := D.d 0 a

structure UnitPair (c : L.Test Z X V) where
  b : (L.hom V X).X 0
  a : (L.hom V Z).X 1
  db : dpos (L.hom V X) b + L.m (zero_add 1) c.f.val a = 0
  da : (L.hom V Z).d 1 a = 0
  t : (L.hom V V).X (-1)
  resolves : (c.check V).app 0 (b,a) + d₁ (L.hom V V) t = L.id V

namespace UnitPair
variable {c : L.Test Z X V} (w : UnitPair c)

theorem obtain_pair (h : c.represents) : Nonempty (UnitPair c) := by
  have hv := (h V).lift (-1)
  norm_num at hv
  obtain ⟨⟨b,a⟩,e,t,r⟩ := hv (L.id V) (L.closed V)
  exact ⟨b,a,congrArg Prod.fst e,neg_eq_zero.mp (congrArg Prod.snd e),t,r⟩

theorem compose {v : (L.hom T V).X 0} (dv : (L.hom T V).d 0 v = 0) :
    (mappingCone (post T c.f)).d 0
      (L.m (zero_add 0) w.b v,L.m (add_zero 1) w.a v) = 0 := by
  refine Prod.ext ?_ ?_
  · change dpos (L.hom T X) (L.m (zero_add 0) w.b v) +
      L.m (zero_add 1) c.f.val (L.m (add_zero 1) w.a v) = 0
    unfold dpos
    rw [L.leibniz,dv,map_zero,twist_zero,add_zero,
      ← L.reassoc (zero_add 1) (add_zero 1) (add_zero 1) (zero_add 1)]
    change L.m (add_zero 1) ((L.hom V X).d 0 w.b) v +
      L.m (add_zero 1) (L.m (zero_add 1) c.f.val w.a) v = 0
    erw [← LinearMap.add_apply,← map_add,w.db,map_zero,LinearMap.zero_apply]
  · change -(L.hom T Z).d 1 (L.m (add_zero 1) w.a v) = 0
    rw [L.leibniz,dv,map_zero,twist_zero,w.da,map_zero,LinearMap.zero_apply,zero_add,neg_zero]

theorem eval {v : (L.hom T V).X 0} (dv : (L.hom T V).d 0 v = 0) :
    (c.check T).app 0 (L.m (zero_add 0) w.b v,L.m (add_zero 1) w.a v) +
      d₁ (L.hom T V) (L.m (add_zero (-1)) w.t v) = v := by
  have r := congrArg (fun f => L.m (zero_add 0) f v) w.resolves
  dsimp only at r
  rw [map_add,LinearMap.add_apply,(L.unit _).1] at r
  unfold d₁
  rw [L.leibniz,dv,map_zero,twist_zero,add_zero]
  change L.m (zero_add 0) c.i.val (L.m (zero_add 0) w.b v) +
      L.m (show (-1:ℤ)+1=0 by decide) c.h (L.m (add_zero 1) w.a v) +
      L.m (zero_add 0) ((L.hom V V).d (-1) w.t) v = v
  rw [← L.reassoc (zero_add 0) (zero_add 0) (zero_add 0) (zero_add 0),
    ← L.reassoc (show (-1:ℤ)+1=0 by decide) (zero_add 0)
      (add_zero 1) (show (-1:ℤ)+1=0 by decide),← LinearMap.add_apply,← map_add]
  exact r

/-- The lift of the identity is an inverse at all probes in degree
zero. We need an explicit two-component boundary, not just equality
in the abstract derived category. -/
theorem realize (h : c.represents) (b : (L.hom T X).X 0) (a : (L.hom T Z).X 1)
    (db : dpos (L.hom T X) b + L.m (zero_add 1) c.f.val a = 0)
    (da : (L.hom T Z).d 1 a = 0) :
    ∃ v : (L.hom T V).X 0, (L.hom T V).d 0 v = 0 ∧
      ∃ g : (L.hom T X).X (-1), ∃ l : (L.hom T Z).X 0,
        d₁ (L.hom T X) g + L.m (zero_add 0) c.f.val l = b - L.m (zero_add 0) w.b v ∧
        -(L.hom T Z).d 0 l = a - L.m (add_zero 1) w.a v := by
  let K := mappingCone (post T c.f)
  let C := c.check T
  let z : K.X 0 := (b,a)
  let v := C.app 0 z
  have dc : K.d 0 z = 0 := Prod.ext db (by
    change -(L.hom T Z).d 1 a = 0
    rw [da,neg_zero])
  have dv : (L.hom T V).d 0 v = 0 := by
    unfold v
    rw [C.comm,dc,map_zero]
  let p : K.X 0 := (L.m (zero_add 0) w.b v,L.m (add_zero 1) w.a v)
  have hp : K.d 0 p = 0 := w.compose dv
  have hh : K.d 0 (z-p) = 0 := by rw [map_sub,dc,hp,sub_zero]
  have v' : C.app 0 p + d₁ (L.hom T V) (L.m (add_zero (-1)) w.t v) = v :=
    w.eval dv
  have d : d₁ (L.hom T V) (L.m (add_zero (-1)) w.t v) = C.app 0 (z-p) := by
    rw [map_sub]
    exact eq_sub_of_add_eq' v'
  have hd := (h T).detect (-1)
  norm_num at hd
  obtain ⟨⟨g,l⟩,e⟩ := hd (z-p) hh _ d
  exact ⟨v,dv,g,l,congrArg Prod.fst e,congrArg Prod.snd e⟩

/-- The empty list may be initialized with a genuinely contractible
ambient cone, not an extra copy of the generator. -/
theorem zero_object (hc : L.Cones) (gen : D) :
    ∃ V, L.GrSplit V gen 0 ∧
      ∃ t : (L.hom V V).X (-1), (L.hom V V).d (-1) t = L.id V := by
  let id : L.ZMap gen gen 0 := ⟨L.id gen,L.closed gen⟩
  obtain ⟨V,c,e,h⟩ := hc gen gen id
  obtain ⟨w⟩ := UnitPair.obtain_pair h
  have df : c.f.val = L.id gen := congrArg Subtype.val e
  have db := w.db
  rw [df,(L.unit _).1] at db
  let t := L.m (add_zero (-1)) c.h w.b + w.t
  have dt : (L.hom V V).d (-1) t = L.id V := by
    unfold t
    rw [map_add,L.leibniz,c.dh,df,(L.unit _).2]
    unfold dpos at db
    rw [eq_neg_of_add_eq_zero_left db,map_neg]
    change L.m (zero_add 0) c.i.val w.b +
      - - (L.m (show (-1:ℤ)+1=0 by decide) c.h w.a) + d₁ (L.hom V V) w.t = _
    rw [neg_neg]
    exact w.resolves
  refine ⟨V,?_,t,dt⟩
  let a : L.ZMap V gen 0 := 0
  let b : L.ZMap gen V 0 := 0
  refine ⟨DiagonalClasses.cls (L.hom V gen) 0 a,DiagonalClasses.cls (L.hom gen V) 0 b,?_⟩
  refine (L.comp_cls (zero_add (0:ℤ)) b a).trans ?_
  apply (DiagonalClasses.cls_eq _ _).mpr
  apply (boundary_at (D:=L.hom V V) (n:=(-1:ℤ)) _).mpr
  refine ⟨-t,?_⟩
  change (L.hom V V).d (-1) (-t) =
    L.m (zero_add 0) (0 : (L.hom gen V).X 0) (0 : (L.hom V gen).X 0) - L.id V
  rw [map_neg,dt,map_zero,zero_sub]

#print axioms zero_object

#print axioms obtain_pair
#print axioms compose
#print axioms eval
#print axioms realize
end UnitPair
end HigherReconstruction.PointRecovery.Morita.Table.Suffix
end

/-! Padded cochain columns, with only the *actual* suffix in each sum.
This algebra also applies when the ambient category has no strict sums. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Suffix
open DiagonalTower DiagonalWeights DiagonalEnriched DiagonalTriangle
open scoped Classical
universe u v w
variable {k : Type u} [Field k] {D : Type w} {L : Table.{u,v,w} k D}
    {N : ℕ} {X : Fin N → D} {S : Finset (Fin N)} {W U T Z V : D}
    {i : Fin N} {n : ℤ} {q : ∀ i j, (L.hom (X j) (X i)).X 1}
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 5500

abbrev Column (L : Table.{u,v,w} k D) (X : Fin N → D) (T : D) (n : ℤ) :=
  ∀ j, (L.hom T (X j)).X n

def row (S : Finset (Fin N)) (q : ∀ i j, (L.hom (X j) (X i)).X 1) (i : Fin N)
    (x : Column L X T n) : (L.hom T (X i)).X (n+1) :=
  ∑ j ∈ S, L.m (add_comm 1 n) (q i j) (x j)

def delta (S : Finset (Fin N)) (q : ∀ i j, (L.hom (X j) (X i)).X 1)
    (x : Column L X T n) : Column L X T (n+1) :=
  fun j => (L.hom T (X j)).d n (x j) + row S q j x

def FlatRow (S : Finset (Fin N)) (q : ∀ i j, (L.hom (X j) (X i)).X 1) (i : Fin N) : Prop :=
  ∀ j ∈ S, (L.hom (X j) (X i)).d 1 (q i j) +
    (∑ v ∈ S, L.m (show (1:ℤ)+1=1+1 from rfl) (q i v) (q v j)) = 0

theorem row_add (x y : Column L X T n) :
    row S q i (x+y) = row S q i x + row S q i y := by
  simp only [row,Pi.add_apply,map_add,Finset.sum_add_distrib]

theorem delta_add (x y : Column L X T n) :
    delta S q (x+y) i = delta S q x i + delta S q y i := by
  simp only [delta,Pi.add_apply,map_add,row_add]
  abel

theorem row_sub {x y z : Column L X T n} (e : ∀ j ∈ S, x j = y j - z j) :
    row S q i x = row S q i y - row S q i z := by
  rw [row,row,row,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [e j hj,map_sub]

theorem row_zero {x : Column L X T n} (e : ∀ j ∈ S, x j = 0) :
    row S q i x = 0 :=
  Finset.sum_eq_zero (fun j hj => by rw [e j hj,map_zero])

/-- The off-diagonal degree-one row is an antichain map, with the
actual Maurer-Cartan sign, before any representation is chosen. -/
theorem row_d (flat : FlatRow S q i) (x : Column L X T n) :
    (L.hom T (X i)).d (n+1) (row S q i x) + row S q i (delta S q x) = 0 := by
  have A (j : Fin N) (hj : j ∈ S) :
      L.m (show (1+1)+n=n+1+1 by omega) ((L.hom (X j) (X i)).d 1 (q i j)) (x j) =
        -(∑ v ∈ S, L.m (add_comm 1 (n+1)) (q i v)
          (L.m (add_comm 1 n) (q v j) (x j))) := by
    rw [eq_neg_of_add_eq_zero_left (flat j hj),map_neg,LinearMap.neg_apply,
      map_sum,LinearMap.sum_apply]
    simp only [L.reassoc (show (1:ℤ)+1=1+1 from rfl) (show (1+1)+n=n+1+1 by omega)
      (add_comm 1 n) (add_comm 1 (n+1))]
  have term (j : Fin N) (hj : j ∈ S) :
      (L.hom T (X i)).d (n+1) (L.m (add_comm 1 n) (q i j) (x j)) +
      L.m (add_comm 1 (n+1)) (q i j) (delta S q x j) =
      -(∑ v ∈ S, L.m (add_comm 1 (n+1)) (q i v) (L.m (add_comm 1 n) (q v j) (x j))) +
      ∑ v ∈ S, L.m (add_comm 1 (n+1)) (q i j) (L.m (add_comm 1 n) (q j v) (x v)) := by
    rw [L.leibniz,delta,row,map_add,map_sum]
    change L.m (show (1+1)+n=n+1+1 by omega) ((L.hom (X j) (X i)).d 1 (q i j)) (x j) +
      -(L.m (add_comm 1 (n+1)) (q i j) ((L.hom T (X j)).d n (x j))) + _ = _
    rw [A j hj]
    abel
  rw [row,row,map_sum,← Finset.sum_add_distrib,Finset.sum_congr rfl term,
    Finset.sum_add_distrib,Finset.sum_neg_distrib,Finset.sum_comm,neg_add_cancel]

def postColumn (p : Column L X U 0) (v : (L.hom T U).X n) : Column L X T n :=
  fun j => L.m (zero_add n) (p j) v

theorem row_post (p : Column L X U 0) (v : (L.hom T U).X n) :
    row S q i (postColumn p v) = L.m (add_comm 1 n) (row S q i p) v := by
  rw [row,row,map_sum,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact (L.reassoc (add_comm 1 0) (add_comm 1 n) (zero_add n) (add_comm 1 n)
    (q i j) (p j) v).symm

theorem delta_post {p : Column L X U 0} (hp : delta S q p i = 0) (v : (L.hom T U).X n) :
    delta S q (postColumn p v) i = postColumn p ((L.hom T U).d n v) i := by
  rw [delta,row_post]
  unfold postColumn
  rw [L.leibniz]
  change L.m (add_comm 1 n) ((L.hom U (X i)).d 0 (p i)) v +
    L.m (zero_add (n+1)) (p i) ((L.hom T U).d n v) + L.m (add_comm 1 n) (row S q i p) v = _
  rw [add_right_comm,← LinearMap.add_apply,← map_add,
    show (L.hom U (X i)).d 0 (p i) + row S q i p = 0 from hp,
    map_zero,LinearMap.zero_apply,zero_add]

theorem post_assoc (p : Column L X U 0) (b : (L.hom V U).X 0) (v : (L.hom T V).X 0) :
    postColumn (postColumn p b) v i = postColumn p (L.m (zero_add 0) b v) i :=
  L.reassoc (zero_add 0) (zero_add 0) (zero_add 0) (zero_add 0) _ _ _

theorem row_insert (hi : i ∉ S) {j : Fin N} (hz : q j i = 0)
    (b : (L.hom T (X i)).X n) (x : Column L X T n) :
    row (insert i S) q j (Function.update x i b) = row S q j x := by
  rw [row,row,Finset.sum_insert hi,hz,map_zero,LinearMap.zero_apply,zero_add]
  apply Finset.sum_congr rfl
  intro v hv
  rw [Function.update_of_ne (show v ≠ i from fun e => hi (e ▸ hv))]

theorem delta_insert_head (hi : i ∉ S) (hz : q i i = 0)
    (b : (L.hom T (X i)).X n) (x : Column L X T n) :
    delta (insert i S) q (Function.update x i b) i =
    (L.hom T (X i)).d n b + row S q i x := by
  rw [delta,row_insert hi hz,Function.update_self]

theorem delta_insert_tail (hi : i ∉ S) {j : Fin N} (hj : j ∈ S) (hz : q j i = 0)
    (b : (L.hom T (X i)).X n) (x : Column L X T n) :
    delta (insert i S) q (Function.update x i b) j = delta S q x j := by
  rw [delta,delta,row_insert hi hz,Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]

#print axioms row_d
#print axioms delta_post
#print axioms delta_insert_tail
end HigherReconstruction.PointRecovery.Morita.Table.Suffix
end

/-! Replace strict graded sums by H⁰-surjective columns in a genuinely
pretriangulated table. This weaker invariant suffices for the marked split. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Suffix
open DiagonalTower DiagonalWeights DiagonalEnriched DiagonalTriangle
open scoped Classical
universe u v w
variable {k : Type u} [Field k] {D : Type w} {L : Table.{u,v,w} k D}
    {N : ℕ} {X : Fin N → D} {S : Finset (Fin N)} {W U T Z V : D}
    {i : Fin N} {n : ℤ} {q : ∀ i j, (L.hom (X j) (X i)).X 1}
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 5500

abbrev bd (S : Finset (Fin N)) (q : ∀ i j, (L.hom (X j) (X i)).X 1)
    (y : Column L X T (-1)) : Column L X T 0 := delta S q y

abbrev dr (S : Finset (Fin N)) (q : ∀ i j, (L.hom (X j) (X i)).X 1) (i : Fin N)
    (y : Column L X T (-1)) : (L.hom T (X i)).X 0 := row S q i y

/-- Surjectivity on H⁰ at *all* probes, with each nullhomotopy
recorded as a cochain for the actual twisted differential. -/
structure Span (L : Table.{u,v,w} k D) (X : Fin N → D)
    (q : ∀ i j, (L.hom (X j) (X i)).X 1) (S : Finset (Fin N)) (U : D) where
  p : Column L X U 0
  closed : ∀ j ∈ S, delta S q p j = 0
  lift : ∀ T (x : Column L X T 0), (∀ j ∈ S, delta S q x j = 0) →
    ∃ v : (L.hom T U).X 0, (L.hom T U).d 0 v = 0 ∧
      ∃ y : Column L X T (-1), ∀ j ∈ S, bd S q y j = x j - postColumn p v j

namespace Span
variable (A : Span L X q S U) (s : Down L Z U)

def empty (L : Table.{u,v,w} k D) (X : Fin N → D)
    (q : ∀ i j, (L.hom (X j) (X i)).X 1) (U : D) : Span L X q ∅ U where
  p := 0
  closed j hj := (Finset.notMem_empty j hj).elim
  lift _ _ _ := ⟨0,map_zero _,0,fun j hj => (Finset.notMem_empty j hj).elim⟩

theorem drow (flat : FlatRow S q i) :
    (L.hom U (X i)).d 1 (row S q i A.p) = 0 := by
  have d := row_d flat A.p
  rw [row_zero A.closed,add_zero] at d
  exact d

def f (flat : FlatRow S q i) : L.ZMap Z (X i) 0 :=
  L.zcomp (show (1:ℤ) + -1 = 0 by decide)
    (show L.ZMap U (X i) 1 from ⟨row S q i A.p, A.drow flat⟩) s.e

theorem f_eq (flat : FlatRow S q i) (x : (L.hom T Z).X (n+1)) :
    L.m (zero_add (n+1)) (A.f s flat).val x =
      row S q i (postColumn A.p (s.lower T n x)) := by
  rw [row_post]
  exact L.reassoc (show (1:ℤ)+ -1=0 by decide) (zero_add (n+1))
    (show -1+(n+1)=n by omega) (add_comm 1 n) _ _ _

theorem lift_shift (x : Column L X T 0) (hc : ∀ j ∈ S, delta S q x j = 0) :
    ∃ a : (L.hom T Z).X 1, (L.hom T Z).d 1 a = 0 ∧
      ∃ y : Column L X T (-1), ∀ j ∈ S,
        bd S q y j = x j - postColumn A.p (s.lower T 0 a) j := by
  obtain ⟨v,dv,y,hy⟩ := A.lift T x hc
  have e := s.lift (T:=T) (-1)
  norm_num at e
  obtain ⟨a,da,b,db⟩ := e v dv
  refine ⟨a,da,y+postColumn A.p b,?_⟩
  intro j hj
  unfold bd
  rw [delta_add]
  change bd S q y j + bd S q (postColumn A.p b) j = _
  rw [hy j hj]
  have post : bd S q (postColumn A.p b) j = postColumn A.p (v - s.lower T 0 a) j := by
    have step := delta_post (A.closed j hj) b
    change bd S q (postColumn A.p b) j = postColumn A.p (d₁ (L.hom T U) b) j at step
    exact step.trans (congrArg (fun t => postColumn A.p t j) (eq_sub_of_add_eq db))
  rw [post]
  simp only [postColumn,map_sub]
  abel

theorem first (hi : i ∉ S) (hz : ∀ j ∈ insert i S, q j i = 0)
    (flat : FlatRow S q i) {c : L.Test Z (X i) V} (eq : c.f = A.f s flat)
    (w : UnitPair c) (j : Fin N) (hj : j ∈ insert i S) :
    delta (insert i S) q (Function.update (postColumn A.p (s.lower V 0 w.a)) i w.b) j = 0 := by
  rcases Finset.mem_insert.mp hj with rfl|hj
  · rw [delta_insert_head hi (hz _ (Finset.mem_insert_self ..)),
      ← A.f_eq s flat,← eq]
    exact w.db
  · rw [delta_insert_tail hi hj (hz _ (Finset.mem_insert_of_mem hj)),
      delta_post (A.closed j hj),s.anti]
    change postColumn A.p (-(s.lower V 1 ((L.hom V Z).d 1 w.a))) j = 0
    rw [w.da,map_zero,neg_zero]
    exact map_zero _

theorem prepare (hi : i ∉ S) (hz : ∀ j ∈ insert i S, q j i = 0)
    (flat : FlatRow S q i) {c : L.Test Z (X i) V} (eq : c.f = A.f s flat)
    (x : Column L X T 0) (hc : ∀ j ∈ insert i S, delta (insert i S) q x j = 0) :
    ∃ a : (L.hom T Z).X 1, (L.hom T Z).d 1 a = 0 ∧
      ∃ y : Column L X T (-1),
      (∀ j ∈ S, bd S q y j = x j - postColumn A.p (s.lower T 0 a) j) ∧
      dpos (L.hom T (X i)) (x i - dr S q i y) + L.m (zero_add 1) c.f.val a = 0 := by
  have h (j : Fin N) (hj : j ∈ insert i S) : delta S q x j = 0 := by
    have f' := hc j hj
    rw [delta,row,Finset.sum_insert hi,hz j hj,map_zero,LinearMap.zero_apply] at f'
    rw [zero_add (∑ v ∈ S, L.m (add_comm 1 0) (q j v) (x v))] at f'
    exact f'
  obtain ⟨a,da,y,hy⟩ := A.lift_shift s x (fun j hj => h j (Finset.mem_insert_of_mem hj))
  refine ⟨a,da,y,hy,?_⟩
  have d := row_d flat y
  change (L.hom T (X i)).d 0 (dr S q i y) + row S q i (bd S q y) = 0 at d
  rw [row_sub hy] at d
  unfold dpos
  rw [map_sub,eq_neg_of_add_eq_zero_left d,eq]
  erw [A.f_eq s flat (n:=0)]
  have he := h i (Finset.mem_insert_self ..)
  rw [delta] at he
  rw [eq_neg_of_add_eq_zero_left he]
  abel

theorem tail_correction {c : L.Test Z (X i) V} (w : UnitPair c)
    (a : (L.hom T Z).X 1) (v : (L.hom T V).X 0)
    (l : (L.hom T Z).X 0) (hl : -(L.hom T Z).d 0 l = a - L.m (add_zero 1) w.a v)
    (j : Fin N) (hj : j ∈ S) :
    bd S q (postColumn A.p (s.lower T (-1) l)) j =
      postColumn A.p (s.lower T 0 a) j -
        postColumn (postColumn A.p (s.lower V 0 w.a)) v j := by
  unfold bd
  rw [delta_post (A.closed j hj),s.anti,← map_neg]
  change postColumn A.p (s.lower T 0 (-((L.hom T Z).d 0 l))) j = _
  rw [hl,map_sub,post_assoc]
  have e : s.lower T 0 (L.m (add_zero 1) w.a v) =
      L.m (zero_add 0) (s.lower V 0 w.a) v := by
    exact (L.reassoc (show (-1:ℤ)+1=0 by decide) (zero_add 0)
      (add_zero 1) (show (-1:ℤ)+1=0 by decide) _ _ _).symm
  rw [e]
  exact map_sub _ _ _

def extend (hi : i ∉ S) (hz : ∀ j ∈ insert i S, q j i = 0)
    (flat : FlatRow S q i) {c : L.Test Z (X i) V} (eq : c.f = A.f s flat)
    (rep : c.represents) (w : UnitPair c) : Span L X q (insert i S) V where
  p := Function.update (postColumn A.p (s.lower V 0 w.a)) i w.b
  closed := A.first s hi hz flat eq w
  lift T x hc := by
    obtain ⟨a,da,y,hy,db⟩ := A.prepare s hi hz flat eq x hc
    obtain ⟨v,dv,g,l,hg,hl⟩ := w.realize rep (x i - dr S q i y) a db da
    refine ⟨v,dv,Function.update (y + postColumn A.p (s.lower T (-1) l)) i g,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with he|hj
    · subst j
      unfold bd
      rw [delta_insert_head hi (hz _ (Finset.mem_insert_self ..)),row_add,
        ← A.f_eq s flat (n:=(-1:ℤ)),← eq]
      simp only [postColumn,Function.update_self]
      rw [add_comm (row S q i y),← add_assoc]
      change d₁ (L.hom T (X i)) g + L.m (zero_add 0) c.f.val l + dr S q i y = _
      rw [hg]
      abel
    · unfold bd
      rw [delta_insert_tail hi hj (hz _ (Finset.mem_insert_of_mem hj)),delta_add]
      change bd S q y j + bd S q (postColumn A.p (s.lower T (-1) l)) j = _
      rw [hy j hj,A.tail_correction s w a v l hl j hj]
      unfold postColumn
      rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
      abel

#print axioms f
#print axioms prepare
#print axioms tail_correction
#print axioms extend
end Span
end HigherReconstruction.PointRecovery.Morita.Table.Suffix
end

/-! The marked projection in virtual coordinates is a chain map.
The residual boundary of the cohomological section contributes its
own trace term to the final return homotopy. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Suffix
open DiagonalTower DiagonalWeights DiagonalEnriched DiagonalTriangle
open scoped Classical
universe u v w
variable {k : Type u} [Field k] {D : Type w} {L : Table.{u,v,w} k D}
    {N : ℕ} {X : Fin N → D} {S : Finset (Fin N)} {W U T Z V : D}
    {i : Fin N} {n : ℤ} {q : ∀ i j, (L.hom (X j) (X i)).X 1}
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 5500

open DiagonalClasses
namespace Witness
variable (R : Witness L X q S T)

def trace (x : Column L X V n) : (L.hom V T).X n :=
  ∑ i ∈ S, L.m (zero_add n) (R.ep i) (x i)

theorem trace_d (x : Column L X V n) :
    (L.hom V T).d n (R.trace x) = R.trace (delta S q x) := by
  have e (j : Fin N) (hj : j ∈ S) :
      (L.hom V T).d n (L.m (zero_add n) (R.ep j) (x j)) =
      (∑ i ∈ S, L.m (zero_add (n+1)) (R.ep i) (L.m (add_comm 1 n) (q i j) (x j))) +
        L.m (zero_add (n+1)) (R.ep j) ((L.hom V (X j)).d n (x j)) := by
    rw [L.leibniz,R.dp j hj,map_sum,LinearMap.sum_apply]
    change (∑ i, L.m (add_comm 1 n) (L.m (zero_add 1) (R.ep i) (q i j)) (x j)) +
      L.m (zero_add (n+1)) (R.ep j) ((L.hom V (X j)).d n (x j)) = _
    congr 1
    simp only [L.reassoc (zero_add 1) (add_comm 1 n) (add_comm 1 n) (zero_add (n+1))]
    exact (Finset.sum_subset (Finset.subset_univ S) (fun i _ h => by
      rw [R.outP i h,map_zero,LinearMap.zero_apply])).symm
  rw [trace,trace,map_sum,Finset.sum_congr rfl e,Finset.sum_add_distrib,Finset.sum_comm]
  simp only [delta,row,map_add,map_sum,Finset.sum_add_distrib]
  exact add_comm _ _

theorem trace_zero {x : Column L X V n} (e : ∀ j ∈ S, x j = 0) :
    R.trace x = 0 :=
  Finset.sum_eq_zero (fun j hj => by rw [e j hj,map_zero])

theorem trace_sub {x y z : Column L X V n} (e : ∀ j ∈ S, x j = y j - z j) :
    R.trace x = R.trace y - R.trace z := by
  rw [trace,trace,trace,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [e j hj,map_sub]

theorem trace_post (p : Column L X U 0) (v : (L.hom T U).X 0) :
    R.trace (postColumn p v) = L.m (zero_add 0) (R.trace p) v := by
  rw [trace,trace,map_sum,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact (L.reassoc (zero_add 0) (zero_add 0) (zero_add 0) (zero_add 0) _ _ _).symm

theorem trace_back :
    (L.hom T T).d (-1) R.h = R.trace R.ex - L.id T := by
  rw [R.dh,trace]
  congr 1
  exact (Finset.sum_subset (Finset.subset_univ S) (fun i _ h => by rw [R.outX i h,map_zero])).symm

theorem span_closed (j : Fin N) (hj : j ∈ S) :
    delta S q R.ex j = 0 := by
  rw [delta,row]
  exact Eq.trans (congrArg ((L.hom T (X j)).d 0 (R.ex j) + ·)
    (Finset.sum_subset (Finset.subset_univ S) (fun i _ h => by rw [R.outX i h,map_zero]))) (R.dx j hj)

include R in
theorem span_split (A : Span L X q S U) : L.GrSplit T U 0 := by
  obtain ⟨v,dv,y,hy⟩ := A.lift T R.ex R.span_closed
  let a : L.ZMap T U 0 := ⟨v,dv⟩
  let b : L.ZMap U T 0 := ⟨R.trace A.p,(R.trace_d A.p).trans (R.trace_zero A.closed)⟩
  refine ⟨cls (L.hom T U) 0 a,cls (L.hom U T) 0 b,?_⟩
  refine (L.comp_cls (zero_add (0:ℤ)) b a).trans ?_
  apply (cls_eq _ _).mpr
  apply (boundary_at (D:=L.hom T T) (n:=(-1:ℤ)) _).mpr
  refine ⟨R.h - R.trace y,?_⟩
  change (L.hom T T).d (-1) (R.h - R.trace y) =
    L.m (zero_add 0) (R.trace A.p) v - L.id T
  rw [map_sub,R.trace_back,R.trace_d]
  change R.trace R.ex - L.id T - R.trace (bd S q y) = _
  rw [R.trace_sub hy,R.trace_post]
  abel

#print axioms trace_d
#print axioms span_closed
#print axioms span_split
end Witness
end HigherReconstruction.PointRecovery.Morita.Table.Suffix
end
