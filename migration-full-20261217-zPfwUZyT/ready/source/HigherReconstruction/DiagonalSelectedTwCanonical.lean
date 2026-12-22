import HigherReconstruction.DiagonalSelectedTwAdjust
import HigherReconstruction.LMOpened
import HigherReconstruction.LKEvaluate
import HigherReconstruction.KRShiftRows

/-! The attaching morphism is the image of the literal marked
off-diagonal matrix against the shifted *whole* retained tail. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open PointRecovery.Morita PointRecovery.Morita.Table.Suffix DiagonalTower DiagonalEnriched
open scoped Classical TensorProduct
variable {k A O : Type} [Field k] {M : Category.{0,0,1} k} {N : ℕ}
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 185000
set_option maxRecDepth 7000

variable {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}
    {W : Objectwise H g u m} {C : Category.{0,0,1} k} {objects : O → C.Obj}
    {U : UniversalFamily g u m W C objects}
    {D : Grid C objects}

namespace Whole
variable (P : Whole D U) (Y : C.dg.Embedding M.dg) (L : Layout O N) (a : Fin 4)
    (δ : Mat k A N)

local notation "slot" => L.atSlot a
local notation "Yslot" => Y.obj ∘ objects ∘ L.atSlot a
local notation "Q" => P.yoneda Y L a δ

/-- These are the actual independently constructed sums of each retained
twist. Nothing about their cones, comparisons or generation is assumed. -/
def HasSums : Prop :=
  ∀ S : List (Fin N), List.IsSuffix S (active L a) →
    ∃ V, Nonempty (Frame M.dg (Yslot) (P.yoneda Y L a (keep S δ)) S.toFinset V)

/-- All arities along the literal S, followed by the given Yoneda.
No independent readout, attaching arrow or local change of F. -/
def openedRow (i : Fin N) (S : List (Fin N)) (j : Fin N) :
    (M.dg.hom ((Yslot) j) ((Yslot) i)).X 1 :=
  (Y.arrow.f (objects (slot j)) (objects (slot i))).app 1
    (D.read (slot i) (slot j) 1 (onRow P.F (keep S δ) (offRow δ i S) j))

variable (z : Lifted L a P.F D.inc D.g D.raw δ)
include z

theorem common (hs : P.HasSums Y L a δ) (S : List (Fin N))
    (cut : List.IsSuffix S (active L a)) :
    ∃ V, Nonempty (Frame M.dg (Yslot) (Q) S.toFinset V) := by
  obtain ⟨V,⟨A'⟩⟩ := hs S cut
  exact ⟨V,⟨A'.adjust fun i hi j _ => P.yoneda_keep Y L a δ z S cut i
    (List.mem_toFinset.mp hi) j⟩⟩

theorem attach_probe {V Z B : M.Obj} (i : Fin N) (S : List (Fin N))
    (cut : List.IsSuffix (i::S) (active L a))
    (A' : Frame M.dg (Yslot) (Q) S.toFinset V)
    (B' : Frame M.dg (Yslot) (Q) (insert i S.toFinset) B)
    (s : Down M.dg Z V) :
    ∃ t : M.dg.Test Z ((Yslot) i) B,
      t.f.val = M.dg.m (show (1:ℤ) + -1 = 0 by decide)
        (A'.join (P.openedRow Y L a δ i S)) s.e.val ∧
      t.i.val = B'.inc i ∧
      t.h = M.dg.m (zero_add (-1)) (A'.attachIn B') s.e.val ∧
      t.represents := by
  have nd : (i::S).Nodup := by
    obtain ⟨r,e⟩ := cut
    have h : (r ++ i :: S).Nodup := by rw [e]; exact Finset.sort_nodup _ _
    exact (List.nodup_append.mp h).2.1
  have sort : (i::S).Pairwise (· ≤ ·) := by
    obtain ⟨r,e⟩ := cut
    have h : (r ++ i :: S).Pairwise (· ≤ ·) := by rw [e]; exact Finset.sort_sorted _ _
    exact (List.pairwise_append.mp h).2.1
  have hi : i ∉ S.toFinset := fun v => (List.nodup_cons.mp nd).1 (List.mem_toFinset.mp v)
  have hz : ∀ j ∈ insert i S.toFinset, Q j i = 0 := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact P.yoneda_upper Y L a δ z _ _ le_rfl
    · exact P.yoneda_upper Y L a δ z _ _ ((List.pairwise_cons.mp sort).1 _ (List.mem_toFinset.mp hj))
  refine ⟨A'.test B' s hi hz,?_,rfl,rfl,A'.represents B' s hi hz⟩
  have row : (Q) i = P.openedRow Y L a δ i S :=
    funext fun j => P.opened Y L a δ z i S cut j
  change M.dg.m (show (1:ℤ)+ -1=0 by decide) (A'.join ((Q) i)) s.e.val = _
  rw [row]

#print axioms common
#print axioms attach_probe
end Whole
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
end

/-! Ordered cone tower built on the *same* full F, every retained input
twist, and the given active slots. No assumed cone or ladder. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open PointRecovery.Morita PointRecovery.Morita.Table.Suffix DiagonalTower DiagonalEnriched
open scoped Classical TensorProduct
variable {k A O : Type} [Field k] {M : Category.{0,0,1} k} {N : ℕ}
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 185000
set_option maxRecDepth 7000

variable {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}
    {W : Objectwise H g u m} {C : Category.{0,0,1} k} {objects : O → C.Obj}
    {U : UniversalFamily g u m W C objects}
    {D : Grid C objects}

namespace Whole
variable (P : Whole D U) (Y : C.dg.Embedding M.dg) (L : Layout O N) (a : Fin 4)
    (δ : Mat k A N)

local notation "slot" => L.atSlot a
local notation "Yslot" => Y.obj ∘ objects ∘ L.atSlot a
local notation "Q" => P.yoneda Y L a δ

variable (z : Lifted L a P.F D.inc D.g D.raw δ)
    (hs : P.HasSums Y L a δ) (sh : M.dg.Shifts) (gen : O)
    (cells : ∀ i ∈ L.active a, M.dg.GrSplit (Y.obj (objects (L.atSlot a i))) (Y.obj (objects gen)) (L.shift (L.atSlot a i)))
include z hs sh cells

theorem order (S : List (Fin N)) (cut : List.IsSuffix S (active L a)) (B : M.Obj)
    (B' : Frame M.dg (Yslot) (Q) S.toFinset B) :
    OrderedCells M (Y.obj (objects gen)) (S.map (Yslot)) B := by
  induction S generalizing B with
  | nil =>
    change Frame M.dg (Yslot) (Q) ∅ B at B'
    exact .empty (B'.empty_split _)
  | cons i S ih =>
    have rest := suffix_drop cut
    obtain ⟨V,⟨A'⟩⟩ := P.common Y L a δ z hs S rest
    obtain ⟨Z,zs⟩ := sh V (-1)
    obtain ⟨s⟩ := Down.available zs
    have hi : i ∈ L.active a := (Finset.mem_sort _).mp (cut.subset (List.mem_cons_self ..))
    rw [List.toFinset_cons] at B'
    obtain ⟨t,_,_,_,rep⟩ := P.attach_probe Y L a δ z i S cut A' B' s
    obtain ⟨e,e',he,_⟩ := zs
    exact .cell (ih rest V A') (cells i hi) ⟨e,e',he⟩ ⟨t,rep⟩

theorem selected (mark : O) (R : Table.Suffix.Witness M.dg (Yslot) (Q) (L.active a) (Y.obj (objects mark))) :
    M.dg.Hull (Y.obj (objects gen)) (Y.obj (objects mark)) := by
  have cut : List.IsSuffix (active L a) (active L a) := ⟨[],rfl⟩
  obtain ⟨V,⟨A'⟩⟩ := P.common Y L a δ z hs _ cut
  have ord := P.order Y L a δ z hs sh gen cells _ cut V A'
  have eq : (active L a).toFinset = L.active a := Finset.sort_toFinset _ _
  rw [eq] at A'
  exact .summand (R.split A') ord.hull

#print axioms order
#print axioms selected
end Whole
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
end

/-! The actual raw F₁ and F₂ on homogeneous shifted coordinate arrows.
The degree of F₂ is -1 after unsuspending. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open PointRecovery.Morita PointRecovery.Morita.Table.Suffix DiagonalTower DiagonalEnriched
open scoped Classical TensorProduct
variable {k A O : Type} [Field k] {M : Category.{0,0,1} k} {N : ℕ}
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 185000
set_option maxRecDepth 7000

variable {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}
    {W : Objectwise H g u m} {C : Category.{0,0,1} k} {objects : O → C.Obj}
    {U : UniversalFamily g u m W C objects}
    {D : Grid C objects}

namespace Whole
variable (P : Whole D U) {x y z : O} {p q : ℤ} {r s : Letters k A}

/-- Ordinary degree and actual endpoints of an arrow in the minimal table. -/
def At (H : Incidence A O) (g : A → ℤ) (x y : O) (p : ℤ) (r : Letters k A) : Prop :=
  ∀ b ∈ r.support, (H.source b = x ∧ H.target b = y) ∧ g b = p-1

private theorem by_terms {B : Type} (V : Submodule k (Letters k B))
    (f : Letters k A →ₗ[k] Letters k B) (v : Letters k A)
    (ok : ∀ b ∈ v.support, f (Finsupp.single b 1) ∈ V) : f v ∈ V := by
  have e : f = Finsupp.linearCombination k (fun b => f (Finsupp.single b 1)) := by
    apply Finsupp.lhom_ext
    intro b t
    rw [Finsupp.linearCombination_single,← map_smul]
    simp
  rw [e]
  exact combination_mem _ _ v ok

theorem single_support (t : At H g x y p r) :
    D.supported x y p (unary P.F r) := by
  let V := Finsupp.supported k k {b : D.Key | b.1 = (x,y,p)}
  have valid : unary P.F r ∈ V := by
    apply by_terms V (unary P.F) r
    intro a ha
    rw [unary_single]
    apply (Finsupp.mem_supported k _).mpr
    intro b hb
    obtain ⟨⟨i,j⟩,ga⟩ := t a ha
    have path : H.Path x y [a] := .cons i j (.nil y)
    obtain ⟨i',j'⟩ := P.typed path b hb
    have gb := P.grade [a] (by simp) b hb
    simp only [Grid.g,degree,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at gb
    exact Prod.ext i' (Prod.ext j' (show b.1.2.2 = p by omega))
  exact fun _ hb => (Finsupp.mem_supported k _).mp valid hb

theorem pair_support (t : At H g x y p r) (v : At H g y z q s) :
    D.supported x z (p+q-1) (Rectifier.pair P.F r s) := by
  let V := Finsupp.supported k k {b : D.Key | b.1 = (x,z,p+q-1)}
  have valid : Rectifier.pair P.F r s ∈ V := by
    apply by_terms V ((Rectifier.pair P.F).flip s) r
    intro a ha
    apply by_terms V (Rectifier.pair P.F (Finsupp.single a 1)) s
    intro b hb
    rw [Rectifier.pair_single]
    apply (Finsupp.mem_supported k _).mpr
    intro c hc
    obtain ⟨⟨i,j⟩,ga⟩ := t a ha
    obtain ⟨⟨l,w⟩,gb⟩ := v b hb
    have path : H.Path x z [a,b] := .cons i j (.cons l w (.nil z))
    obtain ⟨i',j'⟩ := P.typed path c hc
    have gc := P.grade [a,b] (by simp) c hc
    simp only [Grid.g,degree,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at gc
    exact Prod.ext i' (Prod.ext j' (show c.1.2.2 = p+q-1 by omega))
  exact fun _ hb => (Finsupp.mem_supported k _).mp valid hb

def rectifier : Rectifier k A D.Key := ⟨g,D.g,m,D.raw,P.F,P.chain⟩

theorem mark_closed (t : At H g x y p r) (e : unary m r = 0) :
    (C.dg.hom (objects y) (objects x)).d p (D.read x y p (unary P.F r)) = 0 := by
  have f : unary P.F (unary m r) = unary D.raw (unary P.F r) := P.rectifier.one r
  have f' := congrArg (D.read x y (p+1)) (D.differential x y p (D.read x y p (unary P.F r)))
  rw [D.put_read (P.single_support t),← f,e,map_zero,map_zero,D.read_put] at f'
  exact f'.symm

#print axioms single_support
#print axioms pair_support
#print axioms mark_closed
end Whole
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
end

/-! Desuspension of a marked signed binary inverse after the original
two Taylor terms. The correction by F₂ is essential. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open PointRecovery.Morita PointRecovery.Morita.Table.Suffix DiagonalTower DiagonalEnriched
open scoped Classical TensorProduct
variable {k A O : Type} [Field k] {M : Category.{0,0,1} k} {N : ℕ}
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 185000
set_option maxRecDepth 7000

variable {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}
    {W : Objectwise H g u m} {C : Category.{0,0,1} k} {objects : O → C.Obj}
    {U : UniversalFamily g u m W C objects}
    {D : Grid C objects}

namespace Whole
open DiagonalClasses
variable (P : Whole D U) {x y z : O} {p q : ℤ} {r s : Letters k A}

private theorem dg_product (x y z : O) (p q n : ℤ) (e : p+q=n)
    (a : cell C objects x y p) (b : cell C objects y z q) :
    Rectifier.pair D.raw (D.put x y p a) (D.put y z q b) =
      koszulSign k (p-1) • D.put x z n (C.dg.m e a b) := by
  subst n
  exact D.product x y z p q a b

theorem mark_return (t : At H g x y p r) (v : At H g y x q s) (e : p+q=0)
    (a : unary m r = 0) (b : unary m s = 0)
    (c : Rectifier.pair m r s = koszulSign k (p-1) • Finsupp.single (u x) 1) :
    ∃ h : (C.dg.hom (objects x) (objects x)).X (-1),
      (C.dg.hom (objects x) (objects x)).d (-1) h =
      C.dg.m e (D.read x y p (unary P.F r)) (D.read y x q (unary P.F s)) - C.dg.id (objects x) := by
  let h := D.read x x (-1) (Rectifier.pair P.F r s)
  have ht : D.supported x x (-1) (Rectifier.pair P.F r s) := by
    have t' := P.pair_support t v
    rw [e] at t'
    exact t'
  have prod := dg_product (D:=D) x y x p q 0 e (D.read x y p (unary P.F r)) (D.read y x q (unary P.F s))
  rw [D.put_read (P.single_support t),D.put_read (P.single_support v)] at prod
  have dh := D.differential x x (-1) h
  rw [show D.put x x (-1) h = _ from D.put_read ht] at dh
  have f : unary P.F (Rectifier.pair m r s) =
      Rectifier.pair D.raw (unary P.F r) (unary P.F s) + unary D.raw (Rectifier.pair P.F r s) :=
    P.rectifier.two (x:=r) (y:=s) a b
  rw [c,map_smul,unary_single,P.id,prod,dh] at f
  change _ = _ + D.put x x 0 ((C.dg.hom (objects x) (objects x)).d (-1) h) at f
  have t' := congrArg (D.read x x 0) f
  rw [map_smul,D.read_put,map_add,map_smul,D.read_put,D.read_put] at t'
  rw [ShiftRows.bit] at t'
  by_cases hneg : ShiftRows.negBit (p-1) = true
  · rw [if_pos hneg,neg_one_smul,neg_one_smul] at t'
    refine ⟨h,?_⟩
    exact (eq_sub_of_add_eq' t'.symm).trans (by abel)
  · rw [if_neg hneg,one_smul,one_smul] at t'
    refine ⟨-h,?_⟩
    rw [map_neg]
    exact (congrArg Neg.neg (eq_sub_of_add_eq' t'.symm)).trans (by abel)

include P in
/-- The external data is the literal signed mark and its unit in the
minimal table, not a retraction in C, much less in Perf(C). -/
theorem mark_split (Y : C.dg.Embedding M.dg) (x y : O) (d : ℤ)
    (T : ShiftMark k A) (sx : Bool)
    (valid : T.Valid H g x y d sx (ShiftRows.negBit (-d-1)) m)
    (unit : T.unitTarget = Finsupp.single (u y) 1) :
    M.dg.GrSplit (Y.obj (objects y)) (Y.obj (objects x)) d := by
  have go : unary m T.there = 0 := valid.go_closed
  have ret : unary m T.back = 0 := valid.ret_closed
  have inv := valid.target_inv
  rw [Rectifier.eval_pair,unit,← ShiftRows.bit] at inv
  have t : At H g x y d T.there := valid.go
  have v : At H g y x (-d) T.back := valid.ret
  obtain ⟨h,dh⟩ := P.mark_return v t (neg_add_cancel d) ret go inv
  let a : C.dg.ZMap (objects y) (objects x) d :=
    ⟨D.read x y d (unary P.F T.there),P.mark_closed t go⟩
  let b : C.dg.ZMap (objects x) (objects y) (-d) :=
    ⟨D.read y x (-d) (unary P.F T.back),P.mark_closed v ret⟩
  apply (Y.arrow.graded (objects y) (objects x) d).mp
  refine ⟨cls (C.dg.hom _ _) d a,cls (C.dg.hom _ _) (-d) b,?_⟩
  refine (C.dg.comp_cls (neg_add_cancel d) b a).trans ?_
  apply (cls_eq _ _).mpr
  apply (boundary_at (D:=C.dg.hom (objects y) (objects y)) (n:=(-1:ℤ)) _).mpr
  exact ⟨h,dh⟩

#print axioms mark_return
#print axioms mark_split
end Whole
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
end

/-! Both chosen towers, with their actual signed shift marks, at the two
fixed objects of the same universal Taylor family and Yoneda. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open PointRecovery.Morita PointRecovery.Morita.Table.Suffix DiagonalTower DiagonalEnriched
open scoped Classical TensorProduct
variable {k A O : Type} [Field k] {M : Category.{0,0,1} k} {N : ℕ}
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 185000
set_option maxRecDepth 7000

variable {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}
    {W : Objectwise H g u m} {C : Category.{0,0,1} k} {objects : O → C.Obj}
    {U : UniversalFamily g u m W C objects}
    {D : Grid C objects}

namespace Whole
variable (P : Whole D U) (Y : C.dg.Embedding M.dg) (L : Layout O N)
    (forgetShift : O → O) (e t : O) (d : TwoGeneration k A N)

/-- Input at a shifted slot has only its own two homogeneous rows and
a literal marker. We use the target identity on this slot, not an
implicit equation between arbitrary representatives of units. -/
def SlotMarks (L : Layout O N) (forgetShift : O → O)
    (H : Incidence A O) (g : A → ℤ) (u : O → A) (m : Ops k A) : Prop :=
  ∀ (a : Fin 4) (i : Fin N), i ∈ L.active a →
    ∃ (r : ShiftMark k A) (sx : Bool),
      r.Valid H g (forgetShift (L.atSlot a i)) (L.atSlot a i)
        (L.shift (L.atSlot a i)) sx (ShiftRows.negBit (-L.shift (L.atSlot a i)-1)) m ∧
      r.unitTarget = Finsupp.single (u (L.atSlot a i)) 1

theorem chosen_hulls (s : M.dg.Shifts) (layout : L.Chosen forgetShift e t)
    (diag : L.Diagram H d) (thick : d.Valid m g (fun _ => 0))
    (marks : SlotMarks L forgetShift H g u m)
    (s₂ : P.HasSums Y L 2 (d.twist 2)) (s₃ : P.HasSums Y L 3 (d.twist 3))
    (R₂ : Table.Suffix.Witness M.dg (Y.obj ∘ objects ∘ L.atSlot 2)
      (P.yoneda Y L 2 (d.twist 2)) (L.active 2) (Y.obj (objects t)))
    (R₃ : Table.Suffix.Witness M.dg (Y.obj ∘ objects ∘ L.atSlot 3)
      (P.yoneda Y L 3 (d.twist 3)) (L.active 3) (Y.obj (objects e))) :
    M.dg.Hull (Y.obj (objects e)) (Y.obj (objects t)) ∧
      M.dg.Hull (Y.obj (objects t)) (Y.obj (objects e)) := by
  have slots (a : Fin 4) (gen : O) (label : ∀ i ∈ L.active a, forgetShift (L.atSlot a i) = gen)
      (i : Fin N) (hi : i ∈ L.active a) :
      M.dg.GrSplit ((Y.obj ∘ objects ∘ L.atSlot a) i) (Y.obj (objects gen)) (L.shift (L.atSlot a i)) := by
    obtain ⟨r,sx,v,v'⟩ := marks a i hi
    rw [← label i hi]
    exact P.mark_split Y _ _ _ r sx v v'
  exact ⟨P.selected Y L 2 (d.twist 2) (P.tails L 2 d diag thick)
    s₂ s e (slots 2 e layout.by_e) t R₂,
    P.selected Y L 3 (d.twist 3) (P.tails L 3 d diag thick)
    s₃ s t (slots 3 t layout.by_t) e R₃⟩

#print axioms chosen_hulls
end Whole
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
end
