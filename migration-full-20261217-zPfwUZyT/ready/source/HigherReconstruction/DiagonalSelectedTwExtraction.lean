import HigherReconstruction.DiagonalSelectedTwResolution
import HigherReconstruction.DiagonalSelectedTwRetract
import HigherReconstruction.LRPut
import Mathlib.Algebra.DirectSum.Module


/-! To build finite presentations *before* descent, compare actual
homogeneous composites at different parenthesizations. The following
coproduct is used only as a faithful calculus for signed homogeneous
equalities. It creates no new object in the dg category. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Suffix.Line
open DiagonalTower DiagonalWeights DiagonalEnriched
open scoped DirectSum Classical
universe u v w
variable {k : Type u} [Field k] {D : Type w} {L : Table.{u,v,w} k D}
    {X Y Z W : D} {n p q : ℤ}
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4800

abbrev Total (L : Table.{u,v,w} k D) (X Y : D) := ⨁ n : ℤ, (L.hom X Y).X n

def tag (x : (L.hom X Y).X n) : Total L X Y :=
  DirectSum.lof k ℤ (L.hom X Y).X n x

def mul : Total L Y Z →ₗ[k] Total L X Y →ₗ[k] Total L X Z :=
  DirectSum.toModule k ℤ _ fun i =>
    LinearMap.flip <| DirectSum.toModule k ℤ _ fun j =>
      LinearMap.flip <| (L.m (a:=X) (b:=Y) (c:=Z) (i:=i) (j:=j) rfl).compr₂
        (DirectSum.lof k ℤ (L.hom X Z).X (i+j))

scoped infixr:73 " ◈ " => HigherReconstruction.PointRecovery.Morita.Table.Suffix.Line.mul

theorem tag_inj : Function.Injective (tag (L:=L) (X:=X) (Y:=Y) (n:=n)) :=
  DirectSum.of_injective n

theorem tag_zero : tag (0 : (L.hom X Y).X n) = 0 := map_zero (DirectSum.lof k ℤ (L.hom X Y).X n)

theorem tag_add (x y : (L.hom X Y).X n) : tag (x+y) = tag x + tag y :=
  map_add (DirectSum.lof k ℤ (L.hom X Y).X n) x y

theorem tag_sub (x y : (L.hom X Y).X n) : tag (x-y) = tag x - tag y :=
  map_sub (DirectSum.lof k ℤ (L.hom X Y).X n) x y

theorem tag_neg (x : (L.hom X Y).X n) : tag (-x) = -tag x :=
  map_neg (DirectSum.lof k ℤ (L.hom X Y).X n) x

theorem tag_twist (r : ℤ) (x : (L.hom X Y).X n) : tag (twist r x) = twist r (tag x) :=
  twist_map (DirectSum.lof k ℤ (L.hom X Y).X n) r x

theorem tag_sum {I : Type*} [Fintype I] (v : I → (L.hom X Y).X n) :
    tag (∑ i, v i) = ∑ i, tag (v i) :=
  map_sum (DirectSum.lof k ℤ (L.hom X Y).X n) _ _

theorem tag_mul (e : p + q = n) (y : (L.hom Y Z).X p) (x : (L.hom X Y).X q) :
    tag (L.m e y x) = tag y ◈ tag x := by
  subst n
  unfold tag mul
  rw [DirectSum.toModule_lof,LinearMap.flip_apply,DirectSum.toModule_lof]
  rfl

theorem tag_assoc (z : Total L Z W) (y : Total L Y Z) (x : Total L X Y) :
    (z ◈ y) ◈ x = z ◈ (y ◈ x) := by
  induction z using DirectSum.induction_on with
  | zero => simp only [map_zero,LinearMap.zero_apply]
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
  | of i z =>
    induction y using DirectSum.induction_on with
    | zero => simp only [map_zero,LinearMap.zero_apply]
    | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
    | of j y =>
      induction x using DirectSum.induction_on with
      | zero => simp only [map_zero]
      | add a b ha hb => simp only [map_add,ha,hb]
      | of r x =>
        change (tag z ◈ tag y) ◈ tag x = tag z ◈ (tag y ◈ tag x)
        rw [← tag_mul (show i+j=i+j from rfl),← tag_mul (show i+j+r=i+j+r from rfl),
          L.assoc,tag_mul,tag_mul]

theorem id_left (x : Total L X Y) : tag (L.id Y) ◈ x = x := by
  induction x using DirectSum.induction_on with
  | zero => exact map_zero _
  | add a b ha hb => rw [map_add,ha,hb]
  | of i x =>
    change tag (L.id Y) ◈ tag x = tag x
    rw [← tag_mul (zero_add i),(L.unit _).1]

theorem id_right (x : Total L X Y) : x ◈ tag (L.id X) = x := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero,LinearMap.zero_apply]
  | add a b ha hb => rw [map_add,LinearMap.add_apply,ha,hb]
  | of i x =>
    change tag x ◈ tag (L.id X) = tag x
    rw [← tag_mul (add_zero i),(L.unit _).2]

theorem dmul (e : p + q = n) (y : (L.hom Y Z).X p) (x : (L.hom X Y).X q) :
    tag ((L.hom X Z).d n (L.m e y x)) =
      (tag ((L.hom Y Z).d p y) ◈ tag x) + twist p (tag y ◈ tag ((L.hom X Y).d q x)) := by
  rw [L.leibniz,tag_add,tag_twist,tag_mul,tag_mul]

theorem right_sum {I : Type*} [Fintype I] (z : I → Total L Y Z) (x : Total L X Y) :
    (∑ i, z i ◈ x) = (∑ i, z i) ◈ x := by rw [map_sum,LinearMap.sum_apply]

theorem left_sum {I : Type*} [Fintype I] (z : Total L Y Z) (x : I → Total L X Y) :
    (∑ i, z ◈ x i) = z ◈ (∑ i, x i) := by rw [map_sum]

theorem double_twist {G : Type*} [AddCommGroup G] (r : ℤ) (x : G) :
    twist r (twist r x) = x := by unfold twist; split <;> simp

theorem twist_mul_left (r : ℤ) (z : Total L Y Z) (x : Total L X Y) :
    twist r z ◈ x = twist r (z ◈ x) := by
  unfold twist; split <;> simp

theorem twist_mul_right (r : ℤ) (z : Total L Y Z) (x : Total L X Y) :
    z ◈ twist r x = twist r (z ◈ x) := twist_map _ _ _

theorem pred_twist {G : Type*} [AddCommGroup G] (r : ℤ) (x : G) :
    twist (r-1) x = -twist r x := by
  unfold twist
  split <;> split <;> first | omega | rw [neg_neg] | rfl

theorem twist_commute {G : Type*} [AddCommGroup G] (r s : ℤ) (x : G) :
    twist r (twist s x) = twist s (twist r x) := by
  unfold twist; split_ifs <;> rfl
theorem minus_twist {G : Type*} [AddCommGroup G] (r : ℤ) (x : G) :
    twist (-r) x = twist r x := by
  unfold twist
  split <;> split <;> first | omega | rfl

theorem sub_twist {G : Type*} [AddCommGroup G] (r s : ℤ) (x : G) :
    twist (r-s) x = twist r (twist s x) := by
  unfold twist
  split_ifs <;> first | omega | rw [neg_neg] | rfl

#print axioms tag_inj
#print axioms tag_assoc
#print axioms dmul
end HigherReconstruction.PointRecovery.Morita.Table.Suffix.Line
end


/-! Presenting objects of the original thick hull by finite triangular
matrices in the chosen shifts. The maps in a presentation at level n
have degrees n and −n; their discrepancy from the identity is exact. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Suffix
open DiagonalTower DiagonalWeights DiagonalEnriched DiagonalClasses Line
open scoped Classical
universe u v w
variable {k : Type u} [Field k] {D : Type w} {L : Table.{u,v,w} k D}
    {X Y Z W : D} {n p m : ℤ} {G : ℤ → D}
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5500

structure Edge (L : Table.{u,v,w} k D) (X Y : D) (n : ℤ) where
  a : (L.hom X Y).X n
  b : (L.hom Y X).X (-n)
  h : (L.hom X X).X (-1)
  da : (L.hom X Y).d n a = 0
  db : (L.hom Y X).d (-n) b = 0
  dh : tag ((L.hom X X).d (-1) h) = tag b ◈ tag a - tag (L.id X)

theorem Edge.exists_of (s : L.GrSplit X Y n) : Nonempty (Edge L X Y n) := by
  obtain ⟨a,b,e⟩ := s
  let x := pick (L.hom X Y) n a
  let y := pick (L.hom Y X) (-n) b
  have eq : L.comp (neg_add_cancel n) (cls (L.hom Y X) (-n) y) (cls (L.hom X Y) n x) = L.ident X := by
    unfold x y
    rwa [cls_pick,cls_pick]
  rw [L.comp_cls] at eq
  obtain ⟨h,hh⟩ := (boundary_at (D:=L.hom X X) (n:=(-1:ℤ)) _).mp ((cls_eq _ _).mp eq)
  refine ⟨x.val,y.val,h,x.property,y.property,?_⟩
  change (L.hom X X).d (-1) h = L.m (neg_add_cancel n) y.val x.val - L.id X at hh
  rw [hh,tag_sub]
  exact congrArg (· - tag (L.id X)) (tag_mul (neg_add_cancel n) y.val x.val)

theorem reverse_split (s : L.Shift X Y n) : L.GrSplit Y X (-n) := by
  obtain ⟨a,b,_,h⟩ := s
  refine ⟨b,?_⟩
  have step (r : ℤ) (e : r = n) (v : r + -n = 0) :
      ∃ z : L.Hom X Y r, L.comp v z b = L.ident Y := by
    subst r
    exact ⟨a,h⟩
  exact step _ (neg_neg n) _

/-- A finite indexed collection. Ranks stay injective so the exact
same cells can be padded later at a common width in both directions. -/
structure Roster where
  I : Type
  fin : Fintype I
  first : I
  width : ℕ
  rank : I → ℕ
  inj : Function.Injective rank
  bound : ∀ i, rank i < width
  level : I → ℤ

attribute [instance] Roster.fin

def Roster.one (p : ℤ) : Roster :=
  ⟨Unit,inferInstance,(),1,fun _ => 0,fun _ _ _ => Subsingleton.elim ..,fun _ => by exact Nat.zero_lt_one,fun _ => p⟩

abbrev Roster.append (A B : Roster) : Roster where
  I := A.I ⊕ B.I
  fin := inferInstance
  first := Sum.inl A.first
  width := A.width + B.width
  rank := Sum.elim A.rank (fun i => A.width + B.rank i)
  inj := by
    rintro (i|i) (j|j) e
    · exact congrArg Sum.inl (A.inj e)
    · have := A.bound i
      change A.rank i = A.width + B.rank j at e
      omega
    · have := A.bound j
      change A.width + B.rank i = A.rank j at e
      omega
    · exact congrArg Sum.inr (B.inj (Nat.add_left_cancel e))
  bound := by
    rintro (i|i)
    · exact lt_of_lt_of_le (A.bound i) (Nat.le_add_right _ _)
    · exact Nat.add_lt_add_left (B.bound i) _
  level := Sum.elim A.level B.level

structure Fold (L : Table.{u,v,w} k D) (G : ℤ → D) (X : D) (n : ℤ) where
  R : Roster
  q : ∀ i j, (L.hom (G (R.level j)) (G (R.level i))).X 1
  upper : ∀ i j, R.rank j ≤ R.rank i → q i j = 0
  flat : ∀ i j, tag ((L.hom (G (R.level j)) (G (R.level i))).d 1 (q i j)) =
    -(∑ t, tag (q i t) ◈ tag (q t j))
  ex : ∀ i, (L.hom X (G (R.level i))).X n
  ep : ∀ i, (L.hom (G (R.level i)) X).X (-n)
  h : (L.hom X X).X (-1)
  dx : ∀ i, tag ((L.hom X (G (R.level i))).d n (ex i)) = -(∑ j, tag (q i j) ◈ tag (ex j))
  dp : ∀ i, tag ((L.hom (G (R.level i)) X).d (-n) (ep i)) =
    twist n (∑ j, tag (ep j) ◈ tag (q j i))
  dh : tag ((L.hom X X).d (-1) h) = (∑ i, tag (ep i) ◈ tag (ex i)) - tag (L.id X)

namespace Fold

def single (e : Edge L X (G p) n) : Fold L G X n where
  R := .one p
  q _ _ := 0
  upper _ _ _ := rfl
  flat _ _ := by simp only [map_zero,tag_zero,Finset.sum_const_zero,neg_zero]
  ex _ := e.a
  ep _ := e.b
  h := e.h
  dx _ := by
    change tag ((L.hom X (G p)).d n e.a) = _
    simp only [e.da,tag_zero,map_zero,LinearMap.zero_apply,Finset.sum_const_zero,neg_zero]
  dp _ := by
    change tag ((L.hom (G p) X).d (-n) e.b) = _
    simp only [e.db,tag_zero,map_zero,Finset.sum_const_zero,twist_zero]
  dh := by
    change tag ((L.hom X X).d (-1) e.h) =
      (∑ _ : Unit, tag e.b ◈ tag e.a) - tag (L.id X)
    simpa using e.dh

theorem generator (g : ∀ i, L.Shift (G i) X i) (n : ℤ) : Nonempty (Fold L G X n) := by
  have sp := reverse_split (g (-n))
  rw [neg_neg] at sp
  obtain ⟨e⟩ := Edge.exists_of sp
  exact ⟨single e⟩

variable (F : Fold L G Y (m-n)) (e : Edge L X Y n)

def back : (L.hom X X).X (-1) :=
  e.h + twist n (L.m (show -n + (-1+n)=-1 by omega) e.b (L.m rfl F.h e.a))

theorem back_d :
    tag ((L.hom X X).d (-1) (F.back e)) =
    (∑ i, tag (L.m (show -n + -(m-n) = -m by omega) e.b (F.ep i)) ◈
      tag (L.m (show m-n+n=m by omega) (F.ex i) e.a)) - tag (L.id X) := by
  rw [back,map_add,twist_map,tag_add,e.dh,tag_twist,dmul,e.db,tag_zero,map_zero,LinearMap.zero_apply,
    zero_add,minus_twist,double_twist,dmul,e.da,tag_zero,map_zero,twist_zero,add_zero,F.dh]
  simp only [tag_mul,tag_assoc,map_sub,LinearMap.sub_apply,id_left,map_sum,LinearMap.sum_apply]
  abel

def retract : Fold L G X m where
  R := F.R
  q := F.q
  upper := F.upper
  flat := F.flat
  ex i := L.m (show m-n+n=m by omega) (F.ex i) e.a
  ep i := L.m (show -n + -(m-n) = -m by omega) e.b (F.ep i)
  h := F.back e
  dx i := by
    rw [dmul,F.dx,e.da,tag_zero,map_zero,twist_zero,add_zero,map_neg,LinearMap.neg_apply,
      map_sum,LinearMap.sum_apply]
    simp only [tag_mul,tag_assoc]
  dp i := by
    rw [dmul,e.db,tag_zero,map_zero,LinearMap.zero_apply,zero_add,F.dp,minus_twist,
      twist_mul_right,sub_twist,twist_commute n m,double_twist]
    simp only [map_sum,tag_mul,tag_assoc]
  dh := F.back_d e

#print axioms Edge.exists_of
#print axioms generator
#print axioms retract
end Fold
end HigherReconstruction.PointRecovery.Morita.Table.Suffix
end


/-! Cone closure of finite *original* presentations. The two corrections
in the cone comparison account for the fact that the summands split only
in graded cohomology. No strict inverse of a quasi-isomorphism is used. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Suffix
open DiagonalTower DiagonalWeights DiagonalEnriched DiagonalClasses Line
open scoped Classical
universe u v w
variable {k : Type u} [Field k] {D : Type w} {L : Table.{u,v,w} k D}
    {X Y V : D} {n : ℤ} {G : ℤ → D}
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000

theorem Roster.sum_append (A B : Roster) {R : Type*} [AddCommMonoid R]
    (f : (A.append B).I → R) :
    (∑ i, f i) = (∑ i : A.I, f (Sum.inl i)) + ∑ j : B.I, f (Sum.inr j) :=
  Fintype.sum_sum_type _

namespace Fold
variable (F : Fold L G Y n) (B : Fold L G X (n-1))
    {c : L.Test X Y V} (w : UnitPair c)

def cross (c : L.Test X Y V) (i : F.R.I) (j : B.R.I) :
    (L.hom (G (B.R.level j)) (G (F.R.level i))).X 1 :=
  twist n (L.m (show n + -(n-1) = 1 by omega) (F.ex i)
    (L.m (zero_add _) c.f.val (B.ep j)))

theorem cross_d (c : L.Test X Y V) (i : F.R.I) (j : B.R.I) :
    tag ((L.hom (G (B.R.level j)) (G (F.R.level i))).d 1 (F.cross B c i j)) =
      -((∑ v, tag (F.q i v) ◈ tag (F.cross B c v j)) +
        ∑ v, tag (F.cross B c i v) ◈ tag (B.q v j)) := by
  rw [cross,twist_map,tag_twist,dmul,F.dx,dmul,show (L.hom X Y).d 0 c.f.val = 0 from c.f.property,
    tag_zero,map_zero,LinearMap.zero_apply,zero_add,B.dp,pred_twist]
  simp only [cross,tag_mul,tag_twist,map_sum,LinearMap.sum_apply,tag_assoc,map_neg,LinearMap.neg_apply]
  unfold twist
  split_ifs <;> first | omega | (simp [tag_assoc] <;> abel)

def joined (c : L.Test X Y V) : ∀ i j : (F.R.append B.R).I,
    (L.hom (G ((F.R.append B.R).level j)) (G ((F.R.append B.R).level i))).X 1
  | Sum.inl i, Sum.inl j => F.q i j
  | Sum.inl i, Sum.inr j => F.cross B c i j
  | Sum.inr _, Sum.inl _ => 0
  | Sum.inr i, Sum.inr j => B.q i j

theorem joined_upper (c : L.Test X Y V) (i j : (F.R.append B.R).I)
    (e : (F.R.append B.R).rank j ≤ (F.R.append B.R).rank i) :
    F.joined B c i j = 0 := by
  rcases i with (i|i) <;> rcases j with (j|j)
  · exact F.upper i j e
  · have := F.R.bound i
    change F.R.width + B.R.rank j ≤ F.R.rank i at e
    omega
  · rfl
  · exact B.upper i j (Nat.le_of_add_le_add_left e)

theorem joined_flat (c : L.Test X Y V) (i j : (F.R.append B.R).I) :
    tag ((L.hom (G ((F.R.append B.R).level j)) (G ((F.R.append B.R).level i))).d 1
      (F.joined B c i j)) =
      -(∑ v, tag (F.joined B c i v) ◈ tag (F.joined B c v j)) := by
  rw [Roster.sum_append]
  rcases i with (i|i) <;> rcases j with (j|j)
  · simp only [joined,tag_zero,map_zero,Finset.sum_const_zero,add_zero]
    exact F.flat i j
  · exact F.cross_d B c i j
  · simp only [joined,map_zero,tag_zero,LinearMap.zero_apply,Finset.sum_const_zero,add_zero,neg_zero]
  · simp only [joined,tag_zero,map_zero,LinearMap.zero_apply,Finset.sum_const_zero,zero_add]
    exact B.flat i j

def head : (L.hom V Y).X 0 :=
  w.b - L.m (zero_add 0) c.f.val (L.m (show (-1:ℤ)+1=0 by decide) B.h w.a)

def arm (c : L.Test X Y V) : (L.hom X V).X (-1) :=
  c.h + L.m (zero_add (-1)) c.i.val (L.m (add_zero (-1)) F.h c.f.val)

theorem head_d :
    tag ((L.hom V Y).d 0 (B.head w)) =
    -(tag c.f.val ◈ ((∑ v, tag (B.ep v) ◈ tag (B.ex v)) ◈ tag w.a)) := by
  have db : tag ((L.hom V Y).d 0 w.b) = -(tag c.f.val ◈ tag w.a) := by
    have e := congrArg tag (eq_neg_of_add_eq_zero_left w.db)
    rw [tag_neg,tag_mul] at e
    exact e
  rw [head,map_sub,tag_sub,db,dmul,show (L.hom X Y).d 0 c.f.val = 0 from c.f.property,
    tag_zero,map_zero,LinearMap.zero_apply,zero_add,dmul,B.dh,w.da,tag_zero,map_zero,
    twist_zero,add_zero]
  change _ - tag c.f.val ◈ (( _ - tag (L.id X)) ◈ tag w.a) = _
  rw [map_sub,LinearMap.sub_apply,id_left,map_sub]
  abel

theorem arm_first (c : L.Test X Y V) :
    tag ((L.hom X V).d (-1) c.h) = tag c.i.val ◈ tag c.f.val := by
  rw [c.dh]
  exact tag_mul (show (0:ℤ)+0= -1+1 by decide) c.i.val c.f.val
theorem arm_d (c : L.Test X Y V) :
    tag ((L.hom X V).d (-1) (F.arm c)) =
    tag c.i.val ◈ ((∑ v, tag (F.ep v) ◈ tag (F.ex v)) ◈ tag c.f.val) := by
  rw [arm,map_add,tag_add,arm_first c,dmul,show (L.hom Y V).d 0 c.i.val = 0 from c.i.property,
    tag_zero,map_zero,LinearMap.zero_apply,zero_add,dmul,F.dh,
    show (L.hom X Y).d 0 c.f.val = 0 from c.f.property,tag_zero,map_zero,twist_zero,add_zero]
  change _ + tag c.i.val ◈ ((_ - tag (L.id Y)) ◈ tag c.f.val) = _
  rw [map_sub,LinearMap.sub_apply,id_left,map_sub]
  abel

def column : ∀ i : (F.R.append B.R).I, (L.hom V (G ((F.R.append B.R).level i))).X n
  | Sum.inl i => L.m (add_zero n) (F.ex i) (B.head w)
  | Sum.inr i => L.m (sub_add_cancel n 1) (B.ex i) w.a

def line (c : L.Test X Y V) : ∀ i : (F.R.append B.R).I, (L.hom (G ((F.R.append B.R).level i)) V).X (-n)
  | Sum.inl i => L.m (zero_add (-n)) c.i.val (F.ep i)
  | Sum.inr i => L.m (show -1 + -(n-1) = -n by omega) (F.arm c) (B.ep i)

theorem column_d (i : (F.R.append B.R).I) :
    tag ((L.hom V (G ((F.R.append B.R).level i))).d n (F.column B w i)) =
    -(∑ j, tag (F.joined B c i j) ◈ tag (F.column B w j)) := by
  rw [Roster.sum_append]
  rcases i with (i|i)
  · change tag ((L.hom V (G (F.R.level i))).d n (L.m (add_zero n) (F.ex i) (B.head w))) =
      -((∑ j, tag (F.q i j) ◈ tag (L.m (add_zero n) (F.ex j) (B.head w))) +
        ∑ j, tag (F.cross B c i j) ◈ tag (L.m (sub_add_cancel n 1) (B.ex j) w.a))
    rw [dmul,F.dx,B.head_d]
    unfold cross twist
    split <;> simp [tag_mul,tag_neg,tag_assoc] <;> abel
  · simp only [column,joined,tag_zero,map_zero,LinearMap.zero_apply,Finset.sum_const_zero,zero_add]
    change tag ((L.hom V (G (B.R.level i))).d n (L.m (sub_add_cancel n 1) (B.ex i) w.a)) =
      -(∑ j, tag (B.q i j) ◈ tag (L.m (sub_add_cancel n 1) (B.ex j) w.a))
    rw [dmul,B.dx,w.da,tag_zero,map_zero,twist_zero,add_zero,map_neg,LinearMap.neg_apply,
      map_sum,LinearMap.sum_apply]
    simp only [tag_mul,tag_assoc]

theorem line_d (c : L.Test X Y V) (i : (F.R.append B.R).I) :
    tag ((L.hom (G ((F.R.append B.R).level i)) V).d (-n) (F.line B c i)) =
    twist n (∑ j, tag (F.line B c j) ◈ tag (F.joined B c j i)) := by
  rw [Roster.sum_append]
  rcases i with (i|i)
  · simp only [line,joined,tag_zero,map_zero,Finset.sum_const_zero,add_zero]
    change tag ((L.hom (G (F.R.level i)) V).d (-n) (L.m (zero_add (-n)) c.i.val (F.ep i))) =
      twist n (∑ j, tag (L.m (zero_add (-n)) c.i.val (F.ep j)) ◈ tag (F.q j i))
    rw [dmul,show (L.hom Y V).d 0 c.i.val = 0 from c.i.property,
      tag_zero,map_zero,LinearMap.zero_apply,zero_add,F.dp,twist_mul_right]
    simp only [tag_mul,tag_assoc,map_sum]
    rfl
  · change tag ((L.hom (G (B.R.level i)) V).d (-n)
      (L.m (show -1 + -(n-1) = -n by omega) (F.arm c) (B.ep i))) =
      twist n ((∑ j, tag (L.m (zero_add (-n)) c.i.val (F.ep j)) ◈ tag (F.cross B c j i)) +
        ∑ j, tag (L.m (show -1 + -(n-1) = -n by omega) (F.arm c) (B.ep j)) ◈ tag (B.q j i))
    rw [dmul,F.arm_d,B.dp,pred_twist]
    unfold cross
    unfold twist
    split_ifs <;> first | omega | (simp [tag_mul,tag_assoc,tag_neg] <;> abel)

def fixed : (L.hom V V).X (-1) :=
  L.m (zero_add (-1)) c.i.val (L.m (add_zero (-1)) F.h (B.head w)) -
    L.m (add_zero (-1)) c.h (L.m (show (-1:ℤ)+1=0 by decide) B.h w.a) - w.t

theorem fixed_d :
    tag ((L.hom V V).d (-1) (F.fixed B w)) =
    (∑ i, tag (F.line B c i) ◈ tag (F.column B w i)) - tag (L.id V) := by
  have dt : tag ((L.hom V V).d (-1) w.t) =
      tag (L.id V) - (tag c.i.val ◈ tag w.b + tag c.h ◈ tag w.a) := by
    have e := congrArg tag (eq_sub_of_add_eq' w.resolves)
    change tag (d₁ (L.hom V V) w.t) = tag (L.id V -
      (L.m (zero_add 0) c.i.val w.b + L.m (show (-1:ℤ)+1=0 by decide) c.h w.a)) at e
    rw [tag_sub,tag_add,tag_mul,tag_mul] at e
    exact e
  rw [Roster.sum_append,fixed,map_sub,map_sub,tag_sub,tag_sub,dt,dmul,
    show (L.hom Y V).d 0 c.i.val = 0 from c.i.property,tag_zero,map_zero,
    LinearMap.zero_apply,zero_add,dmul,F.dh,B.head_d,dmul,arm_first c,dmul,B.dh,w.da,
    tag_zero,map_zero,twist_zero,add_zero]
  simp only [line,column,arm,head,tag_add,tag_sub,tag_mul,map_sub,LinearMap.sub_apply,
    map_add,LinearMap.add_apply,map_neg,map_sum,LinearMap.sum_apply,
    id_left,tag_assoc,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  simp only [twist,show ((-1:ℤ)%2=0) = False by decide,show ((0:ℤ)%2=0) = True by decide,
    if_false,if_true,neg_neg]
  simp [tag_mul]
  abel

def cone : Fold L G V n where
  R := F.R.append B.R
  q := F.joined B c
  upper := F.joined_upper B c
  flat := F.joined_flat B c
  ex := F.column B w
  ep := F.line B c
  h := F.fixed B w
  dx := F.column_d B w
  dp := F.line_d B c
  dh := F.fixed_d B w

theorem from_hull {K : D} (g : ∀ i, L.Shift (G i) K i) (h : L.Hull K V) (n : ℤ) :
    Nonempty (Fold L G V n) := by
  induction h generalizing n with
  | base => exact generator g n
  | @summand X Y p sp _ ih =>
    obtain ⟨r⟩ := Edge.exists_of sp
    obtain ⟨F⟩ := ih (n-p)
    exact ⟨F.retract r⟩
  | @cone X Y V co _ _ ih jh =>
    obtain ⟨c,hc⟩ := co
    obtain ⟨w⟩ := UnitPair.obtain_pair hc
    obtain ⟨F⟩ := jh n
    obtain ⟨B⟩ := ih (n-1)
    exact ⟨F.cone B w⟩

#print axioms cross_d
#print axioms joined_flat
#print axioms head_d
#print axioms arm_d
#print axioms fixed_d
#print axioms cone
#print axioms from_hull
end Fold
end HigherReconstruction.PointRecovery.Morita.Table.Suffix
end

/-! Pad a finite presentation at degree zero to a common larger
index set. Entries in the new coordinates are literally zero; they
do not contribute either to the twisting or to the marked return. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Suffix
open DiagonalTower DiagonalWeights DiagonalEnriched DiagonalClasses Line
open scoped Classical
universe u v w
variable {k : Type u} [Field k] {D : Type w} {L : Table.{u,v,w} k D}
    {X : D} {N : ℕ} {G : ℤ → D}
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000

namespace Roster
variable (A : Roster) (h : A.width ≤ N)

def index : A.I ↪ Fin N where
  toFun i := ⟨A.rank i,lt_of_lt_of_le (A.bound i) h⟩
  inj' := fun _ _ e => A.inj (congrArg Fin.val e)

def active := Finset.univ.map (A.index h)

def read : Fin N → A.I :=
  letI : Nonempty A.I := ⟨A.first⟩
  Function.invFun (A.index h)

theorem read_self (i : A.I) : A.read h (A.index h i) = i := by
  letI : Nonempty A.I := ⟨A.first⟩
  exact Function.leftInverse_invFun (A.index h).injective i

theorem present (i : A.I) : A.index h i ∈ A.active h :=
  Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩

theorem val_read {i : Fin N} (hi : i ∈ A.active h) :
    A.rank (A.read h i) = i.val := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hi
  rw [A.read_self]
  rfl

theorem over {R : Type*} [AddCommMonoid R] (f : Fin N → R)
    (out : ∀ i ∉ A.active h, f i = 0) :
    (∑ i, f i) = ∑ i : A.I, f (A.index h i) := by
  refine Eq.trans (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => out i hi)).symm ?_
  exact Finset.sum_map _ _ _

abbrev pad (i : Fin N) : ℤ := A.level (A.read h i)
end Roster

namespace Fold
variable (F : Fold L G X 0) (h : F.R.width ≤ N)

def matrix (i j : Fin N) : (L.hom (G (F.R.pad h j)) (G (F.R.pad h i))).X 1 :=
  if i ∈ F.R.active h ∧ j ∈ F.R.active h then F.q (F.R.read h i) (F.R.read h j) else 0

def down (i : Fin N) : (L.hom X (G (F.R.pad h i))).X 0 :=
  if i ∈ F.R.active h then F.ex (F.R.read h i) else 0

def up (i : Fin N) : (L.hom (G (F.R.pad h i)) X).X 0 :=
  if i ∈ F.R.active h then F.ep (F.R.read h i) else 0

theorem sparse (i j : Fin N) (e : i ∉ F.R.active h ∨ j ∉ F.R.active h) :
    F.matrix h i j = 0 := if_neg (fun a => e.elim (· a.1) (· a.2))

theorem strict (i j : Fin N) (e : j ≤ i) : F.matrix h i j = 0 := by
  unfold matrix
  split
  · rename_i a
    exact F.upper _ _ (by rw [F.R.val_read h a.2,F.R.val_read h a.1]; exact e)
  · rfl

theorem unpad (i j : Fin N) :
    (L.hom (G (F.R.pad h j)) (G (F.R.pad h i))).d 1 (F.matrix h i j) +
      (∑ v, L.m (show (1:ℤ)+1=1+1 from rfl) (F.matrix h i v) (F.matrix h v j)) = 0 := by
  by_cases hi : i ∈ F.R.active h
  · by_cases hj : j ∈ F.R.active h
    · apply tag_inj
      rw [tag_add,tag_zero,tag_sum,F.R.over h _ (fun v hv => by
        rw [F.sparse h i v (Or.inr hv),map_zero,LinearMap.zero_apply,tag_zero])]
      simp only [matrix,hi,hj,F.R.present,and_self,if_true]
      rw [F.flat,neg_add_eq_zero]
      refine Finset.sum_congr rfl fun t _ => ?_
      exact (congrArg (fun r => tag (F.q (F.R.read h i) r) ◈ tag (F.q r (F.R.read h j)))
        (F.R.read_self h t).symm).trans
          (tag_mul (show (1:ℤ)+1=1+1 from rfl) (F.q _ _) (F.q _ _)).symm
    · simp only [fun v => F.sparse h v j (Or.inr hj),map_zero,Finset.sum_const_zero,add_zero]
  · simp only [fun v => F.sparse h i v (Or.inl hi),map_zero,LinearMap.zero_apply,
      Finset.sum_const_zero,add_zero]

def rows : Witness L (G ∘ F.R.pad h) (F.matrix h) (F.R.active h) X where
  ex := F.down h
  ep := F.up h
  h := F.h
  outX i hi := if_neg hi
  outP i hi := if_neg hi
  dx i hi := by
    apply tag_inj
    rw [tag_add,tag_zero,tag_sum,F.R.over h _ (fun v hv => by
      rw [F.sparse h i v (Or.inr hv),map_zero,LinearMap.zero_apply,tag_zero])]
    simp only [Function.comp_apply,down,matrix,hi,F.R.present,and_self,if_true]
    rw [F.dx,neg_add_eq_zero]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact (congrArg (fun r => tag (F.q (F.R.read h i) r) ◈ tag (F.ex r))
      (F.R.read_self h t).symm).trans
        (tag_mul (show (1:ℤ) + 0 = 0+1 by decide) (F.q _ _) (F.ex _)).symm
  dp i hi := by
    apply tag_inj
    rw [tag_sum,F.R.over h _ (fun v hv => by
      rw [F.sparse h v i (Or.inl hv),map_zero,tag_zero])]
    simp only [Function.comp_apply,up,matrix,hi,F.R.present,and_self,if_true]
    refine (F.dp (F.R.read h i)).trans ?_
    change (∑ j, tag (F.ep j) ◈ tag (F.q j (F.R.read h i))) = _
    refine Finset.sum_congr rfl fun t _ => ?_
    have hh (r : F.R.I) : tag (L.m (zero_add 1) (F.ep r) (F.q r (F.R.read h i))) =
        tag (F.ep r) ◈ tag (F.q r (F.R.read h i)) :=
      tag_mul (show -0 + (1:ℤ) = 1 by decide) (F.ep r) (F.q r (F.R.read h i))
    exact (congrArg (fun r => tag (F.ep r) ◈ tag (F.q r (F.R.read h i)))
      (F.R.read_self h t).symm).trans (hh _).symm
  dh := by
    apply tag_inj
    rw [tag_sub,tag_sum,F.R.over h _ (fun v hv => by rw [down,if_neg hv,map_zero,tag_zero])]
    simp only [up,down,F.R.present,if_true]
    refine F.dh.trans (congrArg (· - tag (L.id X)) ?_)
    refine Finset.sum_congr rfl fun t _ => ?_
    exact (congrArg (fun r => tag (F.ep r) ◈ tag (F.ex r))
      (F.R.read_self h t).symm).trans
        (tag_mul (show -0 + (0:ℤ) = -1+1 by decide) (F.ep _) (F.ex _)).symm

#print axioms strict
#print axioms unpad
#print axioms rows
end Fold
end HigherReconstruction.PointRecovery.Morita.Table.Suffix
end


/-! The finite starting rows are extracted from the *actual* two Hull
derivations, in a shared layout with the chosen origins and shifts. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small.SelectedCells Table.Suffix
open scoped Classical
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6200
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T)
    (P : Fold D.dg (S.obj false) (S.labels.obj S.labels.originT) 0)
    (Q : Fold D.dg (S.obj true) (S.labels.obj S.labels.originE) 0)

abbrev size := P.R.width + Q.R.width + 1

theorem leP : P.R.width ≤ size S P Q := by unfold size; omega
theorem leQ : Q.R.width ≤ size S P Q := by unfold size; omega

def joinedLayout : Layout Slot.{0} (size S P Q) where
  atSlot a i :=
    if a = 0 then S.labels.originT else if a = 1 then S.labels.originE else
    if a = 2 then (false,⟨P.R.pad (leP S P Q) i⟩) else (true,⟨Q.R.pad (leQ S P Q) i⟩)
  active a := if a = 0 then {0} else if a = 1 then {0} else
    if a = 2 then P.R.active (leP S P Q) else Q.R.active (leQ S P Q)
  shift x := x.2.down

theorem marks : (joinedLayout S P Q).Chosen orig S.labels.originE S.labels.originT :=
  ⟨⟨0,rfl,rfl⟩,⟨0,rfl,rfl⟩,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩

def left : RawTw S (joinedLayout S P Q) S.labels.originT 0 2 where
  r := 0
  singleton := rfl
  object := rfl
  q := P.matrix (leP S P Q)
  upper := P.strict (leP S P Q)
  sparse := P.sparse (leP S P Q)
  flat := P.unpad (leP S P Q)
  ret := P.rows (leP S P Q)

def right : RawTw S (joinedLayout S P Q) S.labels.originE 1 3 where
  r := 0
  singleton := rfl
  object := rfl
  q := Q.matrix (leQ S P Q)
  upper := Q.strict (leQ S P Q)
  sparse := Q.sparse (leQ S P Q)
  flat := Q.unpad (leQ S P Q)
  ret := Q.rows (leQ S P Q)

theorem from_selected (byE : D.dg.Hull E T) (byT : D.dg.Hull T E) :
    ∃ (N : ℕ) (L : Layout Slot.{0} N),
      L.Chosen orig S.labels.originE S.labels.originT ∧
      (∀ x, L.shift x = x.2.down) ∧
      Nonempty (RawTw S L S.labels.originT 0 2) ∧
      Nonempty (RawTw S L S.labels.originE 1 3) := by
  have h : D.dg.Hull (anchor E T false) (S.labels.obj S.labels.originT) := by
    rw [S.labels.atT]
    exact byE
  have h' : D.dg.Hull (anchor E T true) (S.labels.obj S.labels.originE) := by
    rw [S.labels.atE]
    exact byT
  obtain ⟨p⟩ := Fold.from_hull (S.shift false) h 0
  obtain ⟨q⟩ := Fold.from_hull (S.shift true) h' 0
  exact ⟨_,joinedLayout S p q,marks S p q,fun _ => rfl,⟨left S p q⟩,⟨right S p q⟩⟩

#print axioms left
#print axioms right
#print axioms from_selected
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
