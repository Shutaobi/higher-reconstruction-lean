import HigherReconstruction.DiagonalSelectedTwRightCone
import HigherReconstruction.DiagonalSelectedTwRightPower
/-! The countable difference 1−shift·e has a right inverse already
in H⁰. The kernel equations force every component to be constant.
This proof uses only e²=e in H⁰, never for a cochain representative. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.DGRight
open DiagonalRight DiagonalTower DiagonalWeights DiagonalEnriched DiagonalTriangle
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
variable {k O : Type} [Field k] {Q : Source.{0,0,0} k}
    {X Y Z : ModuleR Q} {p q n : ℤ}
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 7600

namespace Power
open Table.Karoubi (assoc)
local infixr:78 " ⊚ " => Table.comp (all Q) (zero_add 0)

def partialSum (X : ModuleR Q) : ℕ → (all Q).Hom (seq X) X 0
  | 0 => π X 0
  | n+1 => π X (n+1) - (0 - partialSum X n)

variable (e : (all Q).Hom X X 0)

def diff : (all Q).Hom (seq X) (seq X) 0 :=
  (lift (fun j => π X j - e ⊚ π X (j+1))).choose

theorem read_diff (j : ℕ) :
    π X j ⊚ diff e = π X j - e ⊚ π X (j+1) :=
  (lift (fun j => π X j - e ⊚ π X (j+1))).choose_spec j

theorem read_post (z : (all Q).Hom Y (seq X) 0) (j : ℕ) :
    π X j ⊚ diff e ⊚ z = π X j ⊚ z - e ⊚ π X (j+1) ⊚ z := by
  rw [← assoc,read_diff,Add.left,assoc]

theorem vanishes (z : (all Q).Hom Y (seq X) 0) :
    diff e ⊚ z = 0 ↔ ∀ j, π X j ⊚ z = e ⊚ π X (j+1) ⊚ z := by
  constructor
  · intro h j
    apply sub_eq_zero.mp
    rw [← read_post,h,Add.right_zero]
  · intro h
    apply detect
    intro j
    exact (read_post e z j).trans (sub_eq_zero.mpr (h j))

variable (he : Table.comp (all Q) (zero_add 0) e e = e)
include he

/-- The j-th correction is a finite prefix only. -/
theorem section_exists : ∃ r, diff e ⊚ r = (all Q).ident (seq X) := by
  obtain ⟨r,hr⟩ := lift (fun j => π X j - e ⊚ partialSum X j)
  refine ⟨r,?_⟩
  apply unique
  intro j
  rw [read_post,hr,hr,Add.right,← assoc e e,he,
    show partialSum X (j+1) = π X (j+1) - (0 - partialSum X j) by rw [partialSum],Add.right,
    Add.right,Add.right_zero,(Table.unitH (π X j)).2]
  abel

theorem constant {z : (all Q).Hom Y (seq X) 0} (hz : diff e ⊚ z = 0) :
    (∀ j, π X j ⊚ z = π X 0 ⊚ z) ∧ e ⊚ π X 0 ⊚ z = π X 0 ⊚ z := by
  have t := (vanishes e z).mp hz
  have fixed (j : ℕ) : e ⊚ π X j ⊚ z = π X j ⊚ z := by
    rw [t j,← assoc,he]
  refine ⟨?_,fixed 0⟩
  intro j
  induction j with
  | zero => rfl
  | succ j ih => exact (fixed (j+1)).symm.trans ((t j).symm.trans ih)

theorem diagonal : ∃ z : (all Q).Hom X (seq X) 0,
    diff e ⊚ z = 0 ∧ π X 0 ⊚ z = e := by
  obtain ⟨z,hz⟩ := lift (fun _ : ℕ => e)
  refine ⟨z,(vanishes e z).mpr ?_,hz 0⟩
  intro j
  rw [hz,hz,he]

/-- Apply the kernel equations to the actual countable product. -/
theorem split_of_kernel (K : ModuleR Q) (j : (all Q).Hom K (seq X) 0)
    (hj : diff e ⊚ j = 0)
    (mono : ∀ u v : (all Q).Hom K K 0, j ⊚ u = j ⊚ v → u = v)
    (onto : ∀ z : (all Q).Hom X (seq X) 0, diff e ⊚ z = 0 →
      ∃ p : (all Q).Hom X K 0, j ⊚ p = z) :
    ∃ (i : (all Q).Hom K X 0) (p : (all Q).Hom X K 0),
      p ⊚ i = (all Q).ident K ∧ i ⊚ p = e := by
  obtain ⟨z,hz,hz₀⟩ := diagonal e he
  obtain ⟨p,hp⟩ := onto z hz
  obtain ⟨u,f⟩ := constant e he hj
  obtain ⟨v,_⟩ := constant e he hz
  refine ⟨π X 0 ⊚ j,p,mono _ _ ?_,?_⟩
  · rw [← assoc j p,hp,(Table.unitH j).2]
    apply unique
    intro i
    rw [← assoc,v i,hz₀,f,u i]
  · rw [assoc,hp,hz₀]

#print axioms read_diff
#print axioms vanishes
#print axioms section_exists
#print axioms constant
#print axioms diagonal
#print axioms split_of_kernel
end Power
end HigherReconstruction.PointRecovery.Morita.DGRight
end

/-! The shifted mapping cone represents the kernel of a split
epimorphism in the homotopy category. A chain-level section is
not required. In particular this applies to the difference map
built from a homotopy idempotent. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.DGRight
open DiagonalRight DiagonalTower DiagonalWeights DiagonalEnriched DiagonalTriangle
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
variable {k O : Type} [Field k] {Q : Source.{0,0,0} k}
    {X Y Z : ModuleR Q} {p q n : ℤ}
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 7600

namespace Cell
open Table.Karoubi (assoc)
local infixr:78 " ⊚ " => Table.comp (all Q) (zero_add 0)
local infixr:78 " ⋄ " => Table.comp (all Q) (show (1:ℤ)+ -1=0 by decide)
variable {T : ModuleR Q} (f : Natural X Y)

abbrev arrow : (all Q).Hom X Y 0 := Table.degreeZero (test f).f
abbrev inc : (all Q).Hom Y (coneOf f) 0 := Table.degreeZero (test f).i
def proj : (all Q).Hom (coneOf f) X 1 :=
  cls ((all Q).hom (coneOf f) X) 1 ⟨out f,out_closed f⟩

theorem front_d :
    (maps (coneOf f) Y).d 0 (front f) = -times (zero_add 1) (closedMap f) (out f) := by
  apply graded_ext
  intro i q t h x
  obtain ⟨rfl⟩ : q+1=t := by omega
  rw [maps_d _ i (zero_add q),front_at,front_at]
  change (Y.c i).d q x.1 - ((Y.c i).d q x.1 + (f.atObj i).app (q+1) x.2) =
    -((times (zero_add 1) (closedMap f) (out f)).val i q (q+1) ⟨h⟩ x)
  rw [times_at _ _ _ _ _ (show 1+q=q+1 by omega),out_at]
  change (Y.c i).d q x.1 - ((Y.c i).d q x.1 + (f.atObj i).app (q+1) x.2) =
    -((f.atObj i).app (q+1) x.2)
  abel

theorem zero_proj :
    (all Q).comp (zero_add 1) (arrow f) (proj f) = 0 := by
  rw [arrow, Table.degreeZero,proj,Table.comp_cls]
  apply (Add.null (p:=0) _).mpr
  refine ⟨-front f,?_⟩
  change (maps (coneOf f) Y).d 0 (-front f) = _
  rw [map_neg,front_d,neg_neg]
  rfl

theorem zero_arrow : inc f ⊚ arrow f = 0 := by
  unfold inc arrow Table.degreeZero
  rw [Table.comp_cls]
  exact (Add.null (p:= -1) _).mpr ⟨Cells.snd f,snd_closed f⟩

theorem zero_inc (s : ∃ r, arrow f ⊚ r = (all Q).ident Y) : inc f = 0 := by
  obtain ⟨r,hr⟩ := s
  rw [← (Table.unitH (inc f)).2,← hr,← assoc,zero_arrow,Add.left_zero]

theorem two_d (n : ℤ) (a : ((all Q).hom T Y).X n) (b : ((all Q).hom T X).X (n+1)) :
    ((all Q).hom T (coneOf f)).d n ((test f).ev n T (a,b)) =
    (test f).ev (n+1) T (((all Q).hom T Y).d n a + (Table.post T (test f).f).app (n+1) b,
      -((all Q).hom T X).d (n+1) b) :=
  ((test f).check T).comm n (a,b)

theorem two_proj (a : ((all Q).hom T Y).X (-1)) (b : ((all Q).hom T X).X 0) :
    times (show (1:ℤ)+ -1=0 by decide) (out f) ((test f).ev (-1) T (a,b)) = b :=
  congrArg Prod.snd (split_ev f (-1) (a,b))

theorem lift (g : (all Q).Hom T X 0) (hg : arrow f ⊚ g = 0) :
    ∃ z : (all Q).Hom T (coneOf f) (-1), proj f ⋄ z = g := by
  obtain ⟨w,rfl⟩ := (exacts _ _).mkQ_surjective g
  rw [arrow,Table.degreeZero,Table.comp_cls] at hg
  obtain ⟨a,ha⟩ := (Add.null (p:= -1) _).mp hg
  change ((all Q).hom T Y).d (-1) a = (Table.post T (test f).f).app (-1+1) w.val at ha
  have dz : ((all Q).hom T (coneOf f)).d (-1) ((test f).ev (-1) T (-a,w.val)) = 0 := by
    rw [two_d,map_neg,ha,neg_add_cancel ((Table.post T (test f).f).app (-1+1) w.val),
      show ((all Q).hom T X).d (-1+1) w.val = 0 from w.property,neg_zero]
    exact map_zero _
  refine ⟨cls ((all Q).hom T (coneOf f)) (-1) ⟨_,dz⟩,?_⟩
  rw [proj,Table.comp_cls]
  exact congrArg (cls ((all Q).hom T X) 0) (Subtype.ext (two_proj f _ _))

theorem vanishing (s : ∃ r, arrow f ⊚ r = (all Q).ident Y)
    (z : (all Q).Hom T (coneOf f) (-1)) (hz : proj f ⋄ z = 0) : z = 0 := by
  obtain ⟨w,rfl⟩ := (exacts _ _).mkQ_surjective z
  obtain ⟨⟨a,b⟩,hw⟩ := (bij f T (-1)).surjective w.val
  change (test f).ev (-1) T (a,b) = w.val at hw
  rw [proj,Table.comp_cls] at hz
  obtain ⟨h,hh⟩ := (Add.null (p:= -1) _).mp hz
  change ((all Q).hom T X).d (-1) h =
    times (show (1:ℤ)+ -1=0 by decide) (out f) w.val at hh
  rw [← hw,two_proj] at hh
  let P := Table.post T (test f).f
  have dc : ((all Q).hom T Y).d (-1) (a + P.app (-1) h) = 0 := by
    have dw : ((all Q).hom T (coneOf f)).d (-1) w.val = 0 := w.property
    rw [← hw,two_d] at dw
    have d' := (bij f T 0).injective (dw.trans (map_zero ((test f).ev 0 T)).symm)
    change ((all Q).hom T Y).d (-1) (a + P.app (-1) h) = 0
    rw [map_add,P.comm,hh]
    exact congrArg Prod.fst d'
  let c : (all Q).ZMap T Y (-1) := ⟨_,dc⟩
  have r : cls ((all Q).hom T (coneOf f)) (-1) w =
      (all Q).comp (zero_add (-1)) (inc f) (cls ((all Q).hom T Y) (-1) c) := by
    rw [inc,Table.degreeZero,Table.comp_cls]
    apply (cls_eq _ _).mpr
    apply (boundary_at (n:= -2) _).mpr
    refine ⟨(test f).ev (-2) T (0,-h),?_⟩
    have b0 : ((all Q).zcomp (zero_add (-1)) (test f).i c).val =
        (test f).ev (-1) T (c.val,0) := by
      change ((all Q).m (zero_add (-1)) (test f).i.val c.val) =
        ((all Q).m (zero_add (-1)) (test f).i.val c.val) +
        ((all Q).m (a:=T) (show (-1:ℤ)+0= -1 by decide) (test f).h) 0
      rw [map_zero,add_zero]
    change ((all Q).hom T (coneOf f)).d (-2) ((test f).ev (-2) T (0,-h)) =
      w.val - ((all Q).zcomp (zero_add (-1)) (test f).i c).val
    rw [two_d,b0,← hw,← map_sub]
    apply congrArg ((test f).ev (-1) T)
    apply Prod.ext
    · change ((all Q).hom T Y).d (-2) 0 + P.app (-2+1) (-h) = a - (a + P.app (-1) h)
      rw [map_zero,zero_add,map_neg]
      abel
    · change -((all Q).hom T X).d (-1) (-h) = b - 0
      rw [map_neg,neg_neg,hh,sub_zero]
  rw [zero_inc f s,Add.left_zero] at r
  exact r

theorem mono (s : ∃ r, arrow f ⊚ r = (all Q).ident Y)
    (u v : (all Q).Hom T (coneOf f) (-1)) (e : proj f ⋄ u = proj f ⋄ v) : u = v := by
  apply sub_eq_zero.mp
  apply vanishing f s
  rw [Add.right,e,sub_self]

#print axioms zero_proj
#print axioms zero_arrow
#print axioms zero_inc
#print axioms two_d
#print axioms two_proj
#print axioms lift
#print axioms vanishing
#print axioms mono
end Cell
end HigherReconstruction.PointRecovery.Morita.DGRight
end

/-! Splitting an arbitrary homotopy idempotent of a module using
the kernel of the split countable difference. The kernel object is
the actual cone of a chosen representative, shifted down once. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.DGRight
open DiagonalRight DiagonalTower DiagonalWeights DiagonalEnriched DiagonalTriangle
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
variable {k O : Type} [Field k] {Q : Source.{0,0,0} k}
    {X Y Z : ModuleR Q} {p q n : ℤ}
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 7600

open Table.Karoubi (assoc)
local infixr:78 " ⊚ " => Table.comp (all Q) (zero_add 0)
local infixr:78 " ⋄ " => Table.comp (all Q) (show (1:ℤ)+ -1=0 by decide)

theorem represent_nat (a : (all Q).Hom X Y 0) : ∃ f : Natural X Y, Cell.arrow f = a := by
  obtain ⟨z,rfl⟩ := (exacts _ _).mkQ_surjective a
  exact ⟨natural z,congrArg (cls ((all Q).hom X Y) 0) (Subtype.ext (natural_closed z))⟩

theorem kernel (a : (all Q).Hom X Y 0) (r : ∃ b, a ⊚ b = (all Q).ident Y) :
    ∃ (K : ModuleR Q) (j : (all Q).Hom K X 0), a ⊚ j = 0 ∧
      (∀ u v : (all Q).Hom K K 0, j ⊚ u = j ⊚ v → u=v) ∧
      ∀ (T : ModuleR Q) (z : (all Q).Hom T X 0), a ⊚ z = 0 →
        ∃ p : (all Q).Hom T K 0, j ⊚ p = z := by
  obtain ⟨f,rfl⟩ := represent_nat a
  obtain ⟨K,d,u,ud,du⟩ := all_shifts Q (coneOf f) (-1)
  refine ⟨K,Cell.proj f ⋄ d,?_,?_,?_⟩
  · rw [← (all Q).reassocH (zero_add 1) (show (1:ℤ)+ -1=0 by decide)
      (show (1:ℤ)+ -1=0 by decide) (zero_add 0),Cell.zero_proj,Add.left_zero]
  · intro x y h
    rw [(all Q).reassocH (show (1:ℤ)+ -1=0 by decide) (zero_add 0)
        (add_zero (-1)) (show (1:ℤ)+ -1=0 by decide),
      (all Q).reassocH (show (1:ℤ)+ -1=0 by decide) (zero_add 0)
        (add_zero (-1)) (show (1:ℤ)+ -1=0 by decide)] at h
    have h' := Cell.mono f r _ _ h
    have h'' := congrArg ((all Q).comp (show (1:ℤ)+ -1=0 by decide) u) h'
    rw [← (all Q).reassocH (show (1:ℤ)+ -1=0 by decide) (zero_add 0)
        (add_zero (-1)) (show (1:ℤ)+ -1=0 by decide),
      ← (all Q).reassocH (show (1:ℤ)+ -1=0 by decide) (zero_add 0)
        (add_zero (-1)) (show (1:ℤ)+ -1=0 by decide),ud,
      (Table.unitH x).1,(Table.unitH y).1] at h''
    exact h''
  · intro T z hz
    obtain ⟨w,hw⟩ := Cell.lift f z hz
    refine ⟨u ⋄ w,?_⟩
    rw [(all Q).reassocH (show (1:ℤ)+ -1=0 by decide) (zero_add 0)
        (add_zero (-1)) (show (1:ℤ)+ -1=0 by decide),
      ← (all Q).reassocH (show (-1:ℤ)+1=0 by decide) (zero_add (-1))
        (show (1:ℤ)+ -1=0 by decide) (add_zero (-1)),du,(Table.unitH w).1,hw]

theorem complete (Q : Source.{0,0,0} k) : Table.Karoubi.closed (all Q) := by
  intro X e he
  obtain ⟨K,j,hj,m,h⟩ := kernel (Power.diff e) (Power.section_exists e he)
  exact ⟨K,Power.split_of_kernel e he K j hj m (h X)⟩

/-- The concrete dg envelope: full faithfulness holds on cochains,
not only after taking cohomology. -/
theorem envelope (L : Table.{0,0,0} k O) :
    (∀ i j n, Function.Bijective (((yoneda L).arrow.f i j).app n)) ∧
    (category (src L)).dg.Pretriangulated ∧ Table.Karoubi.closed (category (src L)).dg :=
  ⟨fully_faithful L,pre _,complete _⟩

#print axioms represent_nat
#print axioms kernel
#print axioms complete
#print axioms envelope
end HigherReconstruction.PointRecovery.Morita.DGRight
end
