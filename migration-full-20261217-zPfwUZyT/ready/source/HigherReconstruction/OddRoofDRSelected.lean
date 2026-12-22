import HigherReconstruction.OddRoofVertexContact
import HigherReconstruction.OddRoofDescent
import HigherReconstruction.DiagonalTowerComplex
import HigherReconstruction.OddRoofGridFirst
import HigherReconstruction.OddRoofPolyMaster
import HigherReconstruction.OddRoofFlowRead
import HigherReconstruction.OddRoofSquareJacobi
import HigherReconstruction.OddRoofCFSevenA5

/-! Dolgushev–Rogers on the exact odd/fixed/even roof and the selected
signed angular chart. See Stage.Shift.selected_components and
Stage.Shift.selected_contact for the final application. All degree
changes here are coordinate relabelings, not maps between different
models. No extra quasi-isomorphism or component oracle is used. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof

namespace PolyComparison.Flow
open Finset
open DiscChart
variable [CharZero k] {P : Palette k I} {o : Weight.Labels I} {W : ℕ}

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded

namespace Stage
open HigherReconstruction.DiagonalTower (Cochain Chain Quasi)
variable {M r s p q : ℤ} {j l : Side} {R : Module.End k (Arrays P)}

section
/-! The actual shifted cochain complexes in DR (2.25). Shifted degree n
is the old Lie degree n+1, and Q₁ is d in the symmetric convention here.
No unfiltered quasi-isomorphism is used. -/

def target (P : Palette k I) (j : Side) (M r : ℤ) : Cochain k where
  X n := ↥(tail P j M r (n+1))
  d n := ((dAt P j (n+1)).comp (tail P j M r (n+1)).subtype).codRestrict
    (tail P j M r (n+1+1)) (fun x => tail_d P x.property)
  dd _ x := Subtype.ext (tail_square P x.property)

theorem target_d (x : tail P j M r (p+1)) :
    ((target P j M r).d p x).val = dAt P j (p+1) x.val := rfl

def strict (e : TailQuasi P j l M r R) : Chain (target P j M r) (target P l M r) where
  app n := (R.comp (tail P j M r (n+1)).subtype).codRestrict
    (tail P l M r (n+1)) (fun x => e.preserves x.property)
  comm n x := Subtype.ext (e.chain (n+1) x.val)

theorem strict_at (e : TailQuasi P j l M r R) (x : tail P j M r (p+1)) :
    ((strict e).app p x).val = R x.val := rfl

theorem strict_quasi (e : TailQuasi P j l M r R) : Quasi (strict e) := by
  constructor
  · intro n y hy
    have h : dAt P l (n+1+1) y.val = 0 := congrArg Subtype.val hy
    obtain ⟨x,hx,hc,b,hb,hg⟩ := e.surj y.property h
    rw [add_sub_cancel_right] at hb hg
    refine ⟨⟨x,hx⟩,Subtype.ext hc,⟨b,hb⟩,Subtype.ext ?_⟩
    change R x + dAt P l (n+1) b = y.val
    rw [hg,add_sub_cancel]
  rintro n x hx ⟨b,hb⟩
  have h : dAt P j (n+1+1) x.val = 0 := congrArg Subtype.val hx
  have t : dAt P l (n+1) b.val = R x.val := congrArg Subtype.val hb
  have ht : b.val ∈ tail P l M r (n+1+1-1) := by
    rw [add_sub_cancel_right]; exact b.property
  obtain ⟨a,ha,hg⟩ := e.inj x.property h ht (by rwa [add_sub_cancel_right])
  rw [add_sub_cancel_right] at ha hg
  exact ⟨⟨a,ha⟩,Subtype.ext hg⟩

theorem inclusion_quasi (P : Palette k I) (M r : ℤ) :
    Quasi (strict (fixed_every_tail P M r)) :=
  strict_quasi _

theorem restriction_quasi (P : Palette k I) (M r : ℤ) :
    Quasi (strict (literal_every_tail P M r)) :=
  strict_quasi _

#print axioms target_d
#print axioms strict_at
#print axioms strict_quasi
#print axioms inclusion_quasi
#print axioms restriction_quasi
end

section
def source (k I : Type) [Field k] [DecidableEq I] (W : ℕ) (r : ℤ) : Cochain k where
  X n := ↥(Weight.space k I W (n+1) r)
  d _ := 0
  dd _ _ := rfl

variable (T : Series P W) (hr : 1 ≤ r)

def one (hr : 1 ≤ r) (p : ℤ) :
    (source k I W r).X p →ₗ[k] (target P .even (W:ℤ) r).X p where
  toFun x := ⟨T.first (p+1) x.val,T.first_weight hr x.property⟩
  map_add' x y := Subtype.ext (Grid.first_add T _ _ _
    (Weight.space_mono hr x.property) (Weight.space_mono hr y.property))
  map_smul' _ x := Subtype.ext (Grid.first_scale T _ _ _ (Weight.space_mono hr x.property))

theorem one_at (x : Weight.space k I W (p+1) r) :
    (one T hr p x).val = T.U [(p+1,x.val)] := rfl

def first (hr : 1 ≤ r) (h : Cut.TailQuasi P W T.first) :
    Chain (source k I W r) (target P .even (W:ℤ) r) where
  app := one T hr
  comm n x := by
    change _ = one T hr (n+1) 0
    rw [map_zero]
    exact Subtype.ext (h.closed hr x.property).2

theorem first_at (h : Cut.TailQuasi P W T.first) (x : Weight.space k I W (p+1) r) :
    ((first T hr h).app p x).val = T.first (p+1) x.val := rfl

theorem first_quasi (h : Cut.TailQuasi P W T.first) : Quasi (first T hr h) := by
  constructor
  · intro n y hy
    have hy₀ : dAt P .even (n+1+1) y.val = 0 := congrArg Subtype.val hy
    obtain ⟨x,hx,b,hb,hg⟩ := h.lift hr y.property hy₀
    rw [add_sub_cancel_right] at hb hg
    exact ⟨⟨x,hx⟩,rfl,⟨b,hb⟩,Subtype.ext hg⟩
  rintro n x _ ⟨b,hb⟩
  have h₀ : T.first (n+1+1) x.val = dAt P .even (n+1) b.val := congrArg Subtype.val hb.symm
  have ht : b.val ∈ tail P .even (W:ℤ) r (n+1+1-1) := by
    rw [add_sub_cancel_right]; exact b.property
  have he := h.detect hr x.property ht (by rwa [add_sub_cancel_right])
  exact ⟨0,Subtype.ext he.symm⟩

/-- Every filtered stage, with the same one-slot map. -/
def Every : Prop :=
  ∀ r : ℤ, ∀ hr : 1 ≤ r,
    ∃ f : Chain (source k I W r) (target P .even (W:ℤ) r),
      (∀ n, f.app n = one T hr n) ∧ Quasi f

theorem of_quasi (h : Cut.TailQuasi P W T.first) : Every T :=
  fun _ hr => ⟨first T hr h,fun _ => rfl,first_quasi T hr h⟩

#print axioms one_at
#print axioms first_at
#print axioms first_quasi
#print axioms of_quasi
end

section
variable {T : Series P W}

theorem Every.quasi (e : Every T) : Cut.TailQuasi P W T.first := by
  constructor
  · intro r p x hr hx
    obtain ⟨n,rfl⟩ : ∃ n : ℤ, p = n+1 := ⟨p-1,by omega⟩
    obtain ⟨f,hf,_⟩ := e r hr
    have ht := f.comm n ⟨x,hx⟩
    change _ = f.app _ 0 at ht
    rw [hf,map_zero] at ht
    exact ⟨T.first_weight hr hx,congrArg Subtype.val ht⟩
  · intro r p y hr hy hc
    obtain ⟨n,rfl⟩ : ∃ n : ℤ, p = n+1+1 := ⟨p-2,by omega⟩
    obtain ⟨f,hf,hq⟩ := e r hr
    obtain ⟨x,_,b,hb⟩ := hq.lift n ⟨y,hy⟩ (Subtype.ext hc)
    rw [hf] at hb
    rw [add_sub_cancel_right]
    exact ⟨x.val,x.property,b.val,b.property,congrArg Subtype.val hb⟩
  intro r p x b hr hx hb hc
  obtain ⟨n,rfl⟩ : ∃ n : ℤ, p = n+1+1 := ⟨p-2,by omega⟩
  obtain ⟨f,hf,hq⟩ := e r hr
  rw [add_sub_cancel_right] at hb hc
  obtain ⟨a,ha⟩ := hq.detect n ⟨x,hx⟩ rfl
    ⟨⟨b,hb⟩,by rw [hf]; exact Subtype.ext hc.symm⟩
  exact congrArg Subtype.val ha.symm

theorem every_iff (T : Series P W) : Every T ↔ Cut.TailQuasi P W T.first :=
  ⟨Every.quasi,of_quasi T⟩

theorem every_of_same (h : T.SameFirst o) : Every T :=
  of_quasi T (T.quasi h)

#print axioms Every.quasi
#print axioms every_iff
#print axioms every_of_same
end

section
/-! Change degrees from the dg Lie convention to the shifted (DR) convention.
The same underlying arrays and weights are used. Filtration estimates below
are simultaneous, not merely estimates on a diagonal input. -/

namespace Shift
variable {T : Series P W} {n : ℕ}

def raise (x : Letter k I) : Letter k I := (x.1+1,x.2)
def lower (x : Letter k I) : Letter k I := (x.1-1,x.2)
def D (u : Word k I) : ℤ := (u.map Prod.fst).sum
def admissible (W : ℕ) (u : Word k I) : Prop :=
  ∀ x ∈ u, x.2 ∈ Weight.Pos k I W (x.1+1)

def eval (T : Series P W) (u : Word k I) : Arrays P := T.U (u.map raise)

section
omit [CharZero k] [Fintype I] [DecidableEq I]
@[simp] theorem raise_lower (x : Letter k I) : raise (lower x) = x := by
  simp [raise,lower]
@[simp] theorem lower_raise (x : Letter k I) : lower (raise x) = x := by
  simp [raise,lower]
@[simp] theorem shift_raise (x : Letter k I) : shift (raise x) = x.1 := by
  simp [shift,raise]
@[simp] theorem raised_word (u : Word k I) : (u.map lower).map raise = u := by
  simp [List.map_map,Function.comp_def]
@[simp] theorem out_raised (u : Word k I) : out (u.map raise) = D u + 1 := by
  simp [out,D,List.map_map,Function.comp_def]
theorem D_fn (x : Fin n → Letter k I) : D (List.ofFn x) = ∑ i, (x i).1 := by
  induction n with
  | zero => simp [D]
  | succ n ih =>
    rw [List.ofFn_succ,Fin.sum_univ_succ]
    simpa [D] using congrArg ((x 0).1 + ·) (ih (fun i => x i.succ))
end

section
omit [CharZero k] [Fintype I]
theorem on_word (W : ℕ) (u : Word k I) :
    admissible W u ↔ ∃ r, Bound W r (u.map raise) := by
  constructor
  · induction u with
    | nil => exact fun _ => ⟨0,.empty⟩
    | cons x u ih =>
      intro h
      obtain ⟨r,b⟩ := ih (fun y e => h y (List.mem_cons_of_mem _ e))
      exact ⟨1+r,(Bound.one (h x List.mem_cons_self) le_rfl).concat b⟩
  · rintro ⟨r,b⟩ x hx
    have f : ∀ {r} {v : Word k I}, Bound W r v →
        ∀ y ∈ v, y.2 ∈ Weight.Pos k I W y.1 := by
      intro r v hb
      induction hb with
      | empty => simp
      | snoc _ hs hv ih =>
        intro y hy
        rcases List.mem_append.mp hy with h|h
        · exact ih _ h
        · rw [List.mem_singleton.mp h]
          exact Weight.space_mono hs hv
    exact f b (raise x) (List.mem_map.mpr ⟨_,hx,rfl⟩)

theorem rates_bound (x : Fin n → Letter k I) (a : Fin n → ℤ)
    (ha : ∀ i, 1 ≤ a i) (hx : ∀ i, (x i).2 ∈ Weight.space k I W ((x i).1+1) (a i)) :
    Bound W (∑ i, a i) ((List.ofFn x).map raise) := by
  induction n with
  | zero => simpa using (Bound.empty (W:=W) (k:=k) (I:=I))
  | succ n ih =>
    rw [List.ofFn_succ,List.map_cons,Fin.sum_univ_succ]
    exact (Bound.one (hx 0) (ha 0)).concat
      (ih (fun i => x i.succ) (fun i => a i.succ) (fun i => ha _) (fun i => hx _))
end

/- DR (2.10), all arities in the shifted grading, including the zero empty term. -/
omit [CharZero k] in
theorem filtered (T : Series P W) (x : Fin n → Letter k I) (a : Fin n → ℤ)
    (ha : ∀ i, 1 ≤ a i) (hx : ∀ i, (x i).2 ∈ Weight.space k I W ((x i).1+1) (a i)) :
    eval T (List.ofFn x) ∈ tail P .even (W:ℤ) (∑ i, a i) ((∑ i, (x i).1)+1) := by
  have h := T.estimate (rates_bound x a ha hx)
  rwa [out_raised,D_fn] at h

#print axioms on_word
#print axioms rates_bound
#print axioms filtered
end Shift
end

section
/-! Projected coderivation equation in the shifted convention. The binary
brackets have degree +1. Ordered complementary splittings are counted with
one factor 1/2 on the target; the source picks each two-letter subset once. -/

namespace Shift
variable {T : Series P W} {n : ℕ}

def binary (o : Weight.Labels I) (x y : Letter k I) : Letter k I :=
  (x.1+y.1+1, Weight.χ k x.1 • Weight.br o (x.1+1) (y.1+1) x.2 y.2)

def pre (T : Series P W) (o : Weight.Labels I) (u v : Word k I) : Arrays P :=
  match u with
  | [x,y] => eval T (binary o x y :: v)
  | _ => 0

def post (T : Series P W) (u v : Word k I) : Arrays P :=
  Weight.χ k (D u) • br P .even (D u+1) (D v+1) (eval T u) (eval T v)

def sign (x : Fin n → Letter k I) (s : Finset (Fin n)) : k :=
  Weight.χ k (∑ i ∈ s, ∑ j ∈ sᶜ, if j < i then (x i).1 * (x j).1 else 0)

omit [CharZero k] in
theorem binary_at (o : Weight.Labels I) (x y : Letter k I) :
    combine o (raise x) (raise y) = raise (binary o x y) := by
  apply Prod.ext
  · change x.1+1+(y.1+1) = x.1+y.1+1+1
    omega
  · simp only [combine,shift_raise]; rfl

omit [CharZero k] in
theorem pre_at (T : Series P W) (o : Weight.Labels I) (u v : Word k I) :
    T.incoming o (u.map raise) (v.map raise) = pre T o u v := by
  rcases u with _|⟨x,_|⟨y,_|⟨z,t⟩⟩⟩ <;> simp [Series.incoming,pre,binary_at,eval]

omit [CharZero k] in
theorem post_at (T : Series P W) (u v : Word k I) :
    T.outgoing (u.map raise) (v.map raise) = post T u v := by
  simp [Series.outgoing,eval,post]

section
omit [CharZero k] [Fintype I] [DecidableEq I]
theorem part_at (x : Fin n → Letter k I) (s : Finset (Fin n)) :
    part (raise ∘ x) s = (part x s).map raise := by
  simp only [part,List.map_map]
theorem sign_at (x : Fin n → Letter k I) (s : Finset (Fin n)) :
    koszul (raise ∘ x) s = sign x s := by
  simp [sign,koszul]
end

def identityAt (T : Series P W) (o : Weight.Labels I) (x : Fin n → Letter k I) : Prop :=
  dAt P .even (D (List.ofFn x) + 1) (eval T (List.ofFn x)) +
    (2:k)⁻¹ • (∑ s : Finset (Fin n), sign x s • post T (part x s) (part x sᶜ)) =
    ∑ s : Finset (Fin n), sign x s • pre T o (part x s) (part x sᶜ)

theorem identity_iff (T : Series P W) (o : Weight.Labels I) (x : Fin n → Letter k I) :
    identityAt T o x ↔
    dAt P .even (out (List.ofFn (raise ∘ x))) (T.U (List.ofFn (raise ∘ x))) +
      (2:k)⁻¹ • (∑ s : Finset (Fin n), koszul (raise ∘ x) s •
        T.outgoing (part (raise ∘ x) s) (part (raise ∘ x) sᶜ)) =
      ∑ s : Finset (Fin n), koszul (raise ∘ x) s •
        T.incoming o (part (raise ∘ x) s) (part (raise ∘ x) sᶜ) := by
  rw [← List.map_ofFn]
  simp only [identityAt,sign_at,part_at,post_at,pre_at,out_raised]
  rfl

def Core (T : Series P W) (o : Weight.Labels I) : Prop :=
  ∀ {n} (x : Fin n → Letter k I), admissible W (List.ofFn x) → identityAt T o x

theorem core_iff (T : Series P W) (o : Weight.Labels I) : Core T o ↔ T.Equation o := by
  constructor
  · intro n' n x r b
    have h : raise ∘ (lower ∘ x) = x := by funext i; simp
    have e := (identity_iff T o (lower ∘ x)).mp (n' (lower ∘ x)
      ((on_word W _).mpr ⟨r,by rw [List.map_ofFn,h]; exact b⟩))
    rwa [h] at e
  · intro h n x hx
    obtain ⟨r,b⟩ := (on_word W _).mp hx
    rw [List.map_ofFn] at b
    exact (identity_iff T o x).mpr (h _ _ b)

#print axioms binary_at
#print axioms post_at
#print axioms sign_at
#print axioms identity_iff
#print axioms core_iff
end Shift
end

section
/-! Input symmetry and separate linearity after suspension.
Only the positive input subspaces are used. -/

namespace Shift
variable {T : Series P W} {n : ℕ}

def Swap (T : Series P W) : Prop :=
  ∀ (u v : Word k I) (x y : Letter k I), admissible W (u ++ x::y::v) →
    eval T (u ++ x::y::v) = Weight.χ k (x.1*y.1) • eval T (u ++ y::x::v)

omit [CharZero k] in
theorem swap_iff (T : Series P W) : Swap T ↔ T.Swap := by
  constructor
  · intro h u v x y r b
    have e := h (u.map lower) (v.map lower) (lower x) (lower y)
      ((on_word W _).mpr ⟨r,by simpa only [List.map_append,List.map_cons,raised_word,raise_lower] using b⟩)
    simpa only [eval,List.map_append,List.map_cons,raised_word,raise_lower] using e
  · intro h u v x y h'
    obtain ⟨r,b⟩ := (on_word W _).mp h'
    rw [List.map_append,List.map_cons,List.map_cons] at b
    simpa only [eval,List.map_append,List.map_cons,shift_raise] using
      h (u.map raise) (v.map raise) (raise x) (raise y) r b

omit [CharZero k] in
theorem slot (T : Series P W) (u v : Word k I) (p : ℤ) :
    ∃ f : (Weight.Pos k I W (p+1)) →ₗ[k] Arrays P,
      ∀ x, f x = eval T (u++(p,x.val)::v) := by
  obtain ⟨f,hf⟩ := T.slot (u.map raise) (v.map raise) (p+1)
  exact ⟨f.comp (Weight.Pos k I W (p+1)).subtype,fun x => by
    simpa only [eval,List.map_append,List.map_cons] using hf x.val x.property⟩

theorem dg_iff (T : Series P W) (o : Weight.Labels I) :
    Swap T ∧ Core T o ↔ T.DG o := by
  rw [swap_iff,core_iff]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.symmetric,h.commutes⟩⟩

#print axioms swap_iff
#print axioms slot
#print axioms dg_iff
end Shift
end

section
/-! The arity-one map at every filtered stage is the very same signed HKR
operator. No independently chosen quasi-isomorphism enters DR (2.25). -/

variable {T : Series P W}

theorem first_on_positive (h : T.SameFirst o) (p : ℤ)
    (x : Weight.space k I W p 1) :
    T.first p x.val = Cut.actualFirst P o W p x.val := by
  obtain ⟨d,rfl⟩ : ∃ d : ℤ, p = d-1 := ⟨p+1,by omega⟩
  exact (h d x).trans (Cut.actualFirst_at P o W le_rfl x).symm

theorem one_on_tail (h : T.SameFirst o) (hr : 1 ≤ r) (x : Weight.space k I W (p+1) r) :
    (one T hr p x).val = Cut.actualFirst P o W (p+1) x.val :=
  first_on_positive h (p+1) ⟨x.val,Weight.space_mono hr x.property⟩

theorem shifted_single (h : T.SameFirst o) (hr : 1 ≤ r)
    (x : Weight.space k I W (p+1) r) :
    Shift.eval T [(p,x.val)] = Cut.actualFirst P o W (p+1) x.val :=
  one_on_tail h hr x

theorem every_signed (h : T.SameFirst o) (hr : 1 ≤ r) :
    ∃ f : Chain (source k I W r) (target P .even (W:ℤ) r),
      Quasi f ∧ ∀ (p : ℤ) (x : Weight.space k I W (p+1) r),
        (f.app p x).val = Shift.eval T [(p,x.val)] ∧
        (f.app p x).val = Cut.actualFirst P o W (p+1) x.val := by
  refine ⟨first T hr (T.quasi h),first_quasi T hr (T.quasi h),?_⟩
  exact fun _ x => ⟨rfl,one_on_tail h hr x⟩

#print axioms first_on_positive
#print axioms one_on_tail
#print axioms shifted_single
#print axioms every_signed
end

section
/-! Exact filtration topology on the shifted complexes. Here the mth
quotient is by F^{m+1}; at m=0 it is zero. A common bound in each input
is not needed for the map on limits. -/

def leftIso (k I : Type) [Field k] [DecidableEq I] (W : ℕ) (p : ℤ) :
    (source k I W 1).X p ≃ₗ[k] Weight.limitSpace k I W (p+1) :=
  Weight.complete k I W (p+1)

def rightIso (P : Palette k I) (j : Side) (M p : ℤ) :
    (target P j M 1).X p ≃ₗ[k] limitSpace P j M (p+1) :=
  complete P j M (p+1)

omit [CharZero k] [Fintype I] in
theorem left_at (x y : Weight.Pos k I W (p+1)) (m : ℕ) :
    (leftIso k I W p x).val m = (leftIso k I W p y).val m ↔
      x.val - y.val ∈ Weight.space k I W (p+1) ((m:ℤ)+1) :=
  Weight.window_eq

theorem right_at (x y : Pos P j M (p+1)) (m : ℕ) :
    (rightIso P j M p x).val m = (rightIso P j M p y).val m ↔
      x.val - y.val ∈ tail P j M ((m:ℤ)+1) (p+1) :=
  Submodule.Quotient.eq (layer P j M (p+1) m)

theorem first_continuous (T : Series P W) (x y : Weight.Pos k I W (p+1)) (m : ℕ)
    (e : (leftIso k I W p x).val m = (leftIso k I W p y).val m) :
    (rightIso P .even W p (one T le_rfl p x)).val m =
      (rightIso P .even W p (one T le_rfl p y)).val m := by
  apply (right_at _ _ _).mpr
  have h := T.first_weight (show 1 ≤ (m:ℤ)+1 by omega) ((left_at x y m).mp e)
  have t : ((one T le_rfl p) (x-y)).val ∈ tail P .even W ((m:ℤ)+1) (p+1) := h
  rw [map_sub] at t
  exact t

theorem strict_continuous (D : DRData P j l M R)
    (x y : Pos P j M (p+1)) (m : ℕ)
    (e : (rightIso P j M p x).val m = (rightIso P j M p y).val m) :
    (rightIso P l M p ((strict (D.linear 1)).app p x)).val m =
      (rightIso P l M p ((strict (D.linear 1)).app p y)).val m := by
  apply (right_at _ _ _).mpr
  have h := (D.linear _).preserves ((right_at x y m).mp e)
  rw [map_sub] at h
  exact h

#print axioms leftIso
#print axioms rightIso
#print axioms left_at
#print axioms right_at
#print axioms first_continuous
#print axioms strict_continuous
end

section
/-! The one-simplex sign in DR (2.20)–(2.22), using L ⊗ Ω and writing
the form on the left as in β₀ + dt β₁. A form crossing its own coefficient
has sign (-1)^(form-degree * shifted-degree). Crossing the next coefficient
adds the ordinary tensor Koszul sign. The binary shifted operation itself
contributes (-1)^(first shifted-degree). -/
namespace Shift

namespace Forms

def move (k : Type) [Field k] (e p : ℤ) : k := Weight.χ k (e*p)
def tensorSign (k : Type) [Field k] (e p f q : ℤ) : k :=
  move k e p * move k f q * Weight.χ k (e*q) * Weight.χ k p

section
omit [CharZero k] [Fintype I] [DecidableEq I]
theorem move_dt : move k 1 (-1) = -1 := by
  norm_num [move,Weight.χ]
theorem even_even : tensorSign k 0 0 0 0 = 1 := by
  norm_num [tensorSign,move,Weight.χ]
theorem even_field : tensorSign k 0 0 1 (-1) = -1 := by
  norm_num [tensorSign,move,Weight.χ]
theorem field_even : tensorSign k 1 (-1) 0 0 = 1 := by
  norm_num [tensorSign,move,Weight.χ]
end

/-- Mixed quadratic contribution to the coefficient of dt of the curvature for one antidiagonal (or fixed
time split); both complementary terms are kept until division by two. -/
def cross (k : Type) [Field k] {V : Type} [AddCommGroup V] [Module k V] (x y : V) : V :=
  (2:k)⁻¹ • (tensorSign k 0 0 1 (-1) • x + tensorSign k 1 (-1) 0 0 • y)

theorem cross_eq (k : Type) [Field k] [CharZero k] {V : Type} [AddCommGroup V] [Module k V]
    (x y : V) (h : y = -x) : cross k x y = -x := by
  rw [cross,h,even_field,field_even,one_smul,neg_one_smul,← two_smul k,
    inv_smul_smul₀ (by norm_num : (2:k) ≠ 0)]

omit [CharZero k] in
theorem target_skew (P : Palette k I) (j : Side) (x y : Arrays P) :
    br P j 0 1 y x = -br P j 1 0 x y := by
  simpa [koszulSign] using (skew (wt j.parity P.g) 0 1 y x)

omit [CharZero k] in
theorem source_skew (o : Weight.Labels I) (x y : LP k I) :
    Weight.br o 0 1 y x = -Weight.br o 1 0 x y := by
  simpa [Weight.eps] using Weight.skew o 0 1 y x

#print axioms move_dt
#print axioms even_even
#print axioms cross_eq
#print axioms target_skew
#print axioms source_skew
end Forms
end Shift
end

section
/-! Exact time-coefficient criterion for the source and target one-simplices.
Both orderings of the mixed pair and the linear differential sign are
explicit. No appeal to a general interval preservation premise. -/
namespace Shift

namespace Forms
def targetDt (P : Palette k I) (j : Side) (a b : ℕ → Arrays P) (n : ℕ) : Arrays P :=
  ((n:k)+1) • a (n+1) + move k 1 (-1) • dAt P j 0 (b n) +
    ∑ i ∈ range (n+1), cross k (br P j 1 0 (a i) (b (n-i))) (br P j 0 1 (b (n-i)) (a i))

def sourceDt (o : Weight.Labels I) (a b : ℕ → LP k I) (n : ℕ) : LP k I :=
  ((n+1:ℕ):k) • a (n+1) +
    ∑ u ∈ antidiagonal n,
      cross k (Weight.br o 1 0 (a u.2) (b u.1)) (Weight.br o 0 1 (b u.1) (a u.2))

theorem target_zero (P : Palette k I) (j : Side) (a b : ℕ → Arrays P) (n : ℕ) :
    targetDt P j a b n = 0 ↔
      ((n:k)+1) • a (n+1) = dAt P j 0 (b n) + convBr P j 1 0 a b n := by
  have e : ∀ x y : Arrays P, cross k (br P j 1 0 x y) (br P j 0 1 y x) =
      -br P j 1 0 x y := fun x y => cross_eq k _ _ (target_skew P j x y)
  simp only [targetDt,e,move_dt,neg_one_smul,sum_neg_distrib,← sub_eq_add_neg,sub_sub,
    sub_eq_zero,convBr]

theorem source_zero (o : Weight.Labels I) (a b : ℕ → LP k I) (n : ℕ) :
    sourceDt o a b n = 0 ↔ ((n+1:ℕ):k) • a (n+1) =
      ∑ u ∈ antidiagonal n, Weight.br o 1 0 (a u.2) (b u.1) := by
  have e : ∀ x y : LP k I, cross k (Weight.br o 1 0 x y) (Weight.br o 0 1 y x) =
      -Weight.br o 1 0 x y := fun x y => cross_eq k _ _ (source_skew o x y)
  simp only [sourceDt,e,sum_neg_distrib,← sub_eq_add_neg,sub_eq_zero]

theorem source_edge (o : Weight.Labels I) (W : ℕ) (G F : LP k I) :
    Nonempty (Weight.Step o W G F) ↔
    ∃ a b : ℕ → LP k I, Weight.Time W 1 a ∧ Weight.Time W 0 b ∧ a 0 = G ∧ Weight.AtOne W a F ∧
      (∀ n, (2:k)⁻¹ • (∑ u ∈ antidiagonal n, Weight.br o 1 1 (a u.2) (a u.1)) = 0) ∧
      (∀ n, sourceDt o a b n = 0) := by
  simp only [source_zero]
  exact (Weight.actual k o W).paths G F

theorem target_edge (P : Palette k I) (j : Side) (M : ℤ)
    (G F : Arrays P) (a b : ℕ → Arrays P) :
    MCInterval P j M G F a b ↔ Adic P j M 1 a ∧ Adic P j M 0 b ∧ a 0 = G ∧
      Reaches P j M 1 a F ∧
      (∀ n, dAt P j 1 (a n) + (2:k)⁻¹ • convBr P j 1 1 a a n = 0) ∧
      (∀ n, targetDt P j a b n = 0) := by
  simp only [target_zero]
  exact ⟨fun h => ⟨h.alpha,h.beta,h.start,h.finish,h.curvature,h.evolution⟩,
    fun ⟨ha,hb,hs,hf,hc,he⟩ => ⟨ha,hb,hs,hf,hc,he⟩⟩

#print axioms target_zero
#print axioms source_zero
#print axioms source_edge
#print axioms target_edge
end Forms
end Shift
end

section
/-! Direct shifted DR (2.11) and (2.24) at vertices. Point evaluation
is characterized by all finite weight quotients and is the Taylor expansion
read by the same signed rule on the degree-zero shifted diagonal. -/

namespace Shift
variable {T : Series P W} {n : ℕ}

def summand (T : Series P W) (x : LP k I) (n : ℕ) : Arrays P :=
  ((Nat.factorial (n+1):k)⁻¹) • eval T (List.replicate (n+1) (0,x))

def evaluation (T : Series P W) (x : LP k I) (y : Arrays P) : Prop :=
  ∀ m : ℕ, y - ∑ n ∈ range m, summand T x n ∈ tail P .even (W:ℤ) ((m:ℤ)+1) 1

omit [CharZero k] in
theorem summand_at (T : Series P W) (x : LP k I) (n : ℕ) :
    summand T x n = T.pointRow x n := by
  simp [summand,eval,raise,Series.pointRow]

theorem evaluation_iff (T : Series P W) {x : LP k I} (h : x ∈ Weight.Pos k I W 1)
    (y : Arrays P) : evaluation T x y ↔ y = T.star x := by
  simp only [evaluation,summand_at]
  exact ⟨(T.point_grows h).unique,fun e => by rw [e];exact T.star_cut h⟩

theorem eval_read (T : Series P W) {x : LP k I} (h : x ∈ Weight.Pos k I W 1)
    (y : Arrays P) : evaluation T x y ↔
    ∀ (w : List (E P)) (b : E P),
      (∑ n ∈ range (weight P (W:ℤ) false w b).toNat,
        ((Nat.factorial (n+1):k)⁻¹) * eval T (List.replicate (n+1) (0,x)) w b) = y w b := by
  rw [evaluation_iff T h,eq_comm,T.star_iff h]
  simp only [← summand_at,summand,Pi.smul_apply,Finsupp.smul_apply,smul_eq_mul]

/-- Specialization of the named DR input to shifted data; every equality
of representatives concerns the target component of the *unique* sum,
not the value of an unspecified map carrying the first derivative alone. -/
theorem induced (T : Series P W) (dr : DR22 P o W) (hs : Swap T) (h : Core T o)
    (q : Every T) :
    ∃ e : Quotient (sourceEq o W k) ≃ Quotient (targetEq P W),
      ∀ (x : Left o W k) (y : Arrays P), evaluation T x.val y →
        ∃ hy : MC P .even (W:ℤ) y,
          e (Quotient.mk _ x) = Quotient.mk _ ⟨y,hy⟩ := by
  have g := (dg_iff T o).mp ⟨hs,h⟩
  obtain ⟨e,he⟩ := T.star_classes dr g q.quasi
  refine ⟨e,?_⟩
  intro x y hy
  have hx := ((Weight.actual k o W).vertices _).mp x.property
  rw [(evaluation_iff T hx.1 y).mp hy]
  exact ⟨T.takes_direct g x.property,he x⟩

#print axioms summand_at
#print axioms evaluation_iff
#print axioms eval_read
#print axioms induced
end Shift
end

section
/-! Actual positive-tail roof of DR at shifted vertices. The strict legs
are the fixed inclusion and the same-coefficient restriction map. The
homotopy equivalence of filtered MC spaces remains exactly the existing
named external input. -/

theorem strict_components (D : DRData P j l M R) (dr : DRComponentInput k I)
    {x y : Arrays P} (hx : MC P j M x) (hy : MC P j M y) :
    Joined P j M x y ↔ Joined P l M (R x) (R y) :=
  ⟨map_joined P D,dr P j l M R D x y hx hy⟩

theorem fixed_components (dr : DRComponentInput k I)
    {x y : Arrays P} (hx : MC P .fixed M x) (hy : MC P .fixed M y) :
    Joined P .odd M x y ↔ Joined P .even M (restrict P x) (restrict P y) :=
  (strict_components (inclusion_DR P M) dr hx hy).symm.trans
    (strict_components (literal_DR P M) dr hx hy)

theorem endpoint_components (dr : DRComponentInput k I) (N Z : Graph.Network P)
    (large : 3*((Fintype.card I:ℤ)+1) < M)
    (s : ParitySquare P N) (t : ParitySquare P Z) :
    Joined P .odd M (oddPoint P N) (oddPoint P Z) ↔
      Joined P .even M (evenPoint P N) (evenPoint P Z) := by
  have e := fixed_components dr (diagram P N large s).1 (diagram P Z large t).1
  rwa [endpoint_restrict,endpoint_restrict] at e

namespace Shift
variable {T : Series P W}

/-- The exact three-leg statement. No extension of an odd Taylor rule
is needed; equality on the two even endpoints concerns all words. -/
theorem roof (dr : DR22 P o W) (strictDR : DRComponentInput k I)
    (g : T.DG o) (h₁ : T.SameFirst o)
    (N Z : Graph.Network P) (x y : Left o W k)
    (large : 3*((Fintype.card I:ℤ)+1) < (W:ℤ))
    (s : ParitySquare P N) (t : ParitySquare P Z)
    (a : evaluation T x.val (evenPoint P N)) (b : evaluation T y.val (evenPoint P Z)) :
    Joined P .odd (W:ℤ) (oddPoint P N) (oddPoint P Z) ↔
      Quotient.mk (sourceEq o W k) x = Quotient.mk _ y := by
  obtain ⟨hs,hc⟩ := (dg_iff T o).mpr g
  obtain ⟨e,he⟩ := induced T dr hs hc (every_of_same h₁)
  obtain ⟨hx,ax⟩ := he x _ a
  obtain ⟨hy,by'⟩ := he y _ b
  rw [endpoint_components strictDR N Z large s t,← e.injective.eq_iff,ax,by']
  exact joined_iff_quotient ⟨_,hx⟩ ⟨_,hy⟩

#print axioms strict_components
#print axioms fixed_components
#print axioms endpoint_components
#print axioms roof
end Shift
end

section
/-! The unary and binary identities of the two shifted Lie algebras.
Arguments to B and Q are indexed by unsuspended degrees, so an input
indexed p has degree p−1 and the operation indexed p+q has degree +1. -/

namespace Shift
open Grid.Sym
open Grid.Sym.Power.Slice.Bar.Square

def Q (P : Palette k I) (j : Side) : Norm.Binary k (Arrays P) (Arrays P) :=
  Norm.shifted (bracketL (wt j.parity P.g))

omit [CharZero k] in
theorem symmetric (P : Palette k I) (j : Side) : Norm.Symmetry (Q P j) := by
  apply Norm.shift_rule
  intro p q x y
  rw [bracketL_eval,bracketL_eval]
  exact Taylor.skew _ _ _ _ _

omit [CharZero k] in
theorem value (P : Palette k I) (j : Side) (p q : ℤ) (x y : Arrays P) :
    Q P j p q x y = Weight.χ k (p-1) • br P j p q x y := by
  simp only [Q,Norm.shifted,LinearMap.smul_apply,bracketL_eval,br]

omit [CharZero k] in
theorem post_Q (T : Series P W) (u v : Word k I) :
    post T u v = Q P .even (D u+1) (D v+1) (eval T u) (eval T v) := by
  rw [value,add_sub_cancel_right]
  rfl

omit [CharZero k] in
theorem pre_Q (o : Weight.Labels I) (x y : Letter k I) :
    (binary o x y).2 = Norm.poly k o (x.1+1) (y.1+1) x.2 y.2 := by
  simp only [binary,Norm.poly,Norm.shifted,LinearMap.smul_apply,add_sub_cancel_right]

theorem Q_compatible {x y : Arrays P}
    (hx : x ∈ tail P j M r p) (hy : y ∈ tail P j M s q) :
    Q P j p q x y ∈ tail P j M (r+s) (p+q) := by
  rw [value]
  exact Submodule.smul_mem _ _ ((filtered_lie P j M).compatibility hx hy)

theorem unary_binary {x y : Arrays P}
    (hx : x ∈ Pos P j M p) (hy : y ∈ Pos P j M q) :
    dAt P j (p+q) (Q P j p q x y) +
      Q P j (p+1) q (dAt P j p x) y +
      Weight.χ k (p-1) • Q P j p (q+1) x (dAt P j q y) = 0 := by
  have e : Weight.χ k p = -Weight.χ k (p-1) := by
    simpa using (Weight.sign_step (k:=k) (p-1))
  have f : Weight.χ k (p-1) * koszulSign k p = -1 := by
    change Weight.χ k (p-1) * Weight.χ k p = -1
    rw [e,mul_neg,Weight.sign_square]
  rw [value,value,value,map_smul,(filtered_lie P j M).derivation hx hy,
    smul_add,smul_smul,f,neg_one_smul,add_sub_cancel_right,e,neg_smul,smul_smul,
    Weight.sign_square,one_smul]
  abel

theorem three {x y z : Arrays P}
    (hx : x ∈ Pos P j M p) (hy : y ∈ Pos P j M q) (hz : z ∈ Pos P j M r) :
    Q P j (p+q) r (Q P j p q x y) z +
      Weight.χ k ((q-1)*(r-1)) • Q P j (p+r) q (Q P j p r x z) y +
      (Weight.χ k ((p-1)*(q-1)) * Weight.χ k ((p-1)*(r-1))) •
        Q P j (q+r) p (Q P j q r y z) x = 0 := by
  rw [symmetric P j (p+r) q,symmetric P j (q+r) p]
  simp only [Q,Norm.shifted,LinearMap.smul_apply,map_smul,smul_smul]
  rw [mul_comm (Weight.χ k (p-1)) (Weight.χ k (p+q-1)),phase₁,
    mul_comm (Weight.χ k (p-1)) (Weight.χ k (q-1)),phase₂,
    mul_comm (Weight.χ k (q-1)) (Weight.χ k (p-1)),phase₃,neg_smul]
  simp only [bracketL_eval]
  change Weight.χ k q • br P j (p+q) r (br P j p q x y) z +
    (Weight.χ k q * koszulSign k (p*q)) • br P j q (p+r) y (br P j p r x z)
    + -(Weight.χ k q • br P j p (q+r) x (br P j q r y z)) = 0
  rw [mul_smul,← smul_add,← (filtered_lie P j M).jacobi hx hy hz,add_neg_cancel]

omit [CharZero k] in
theorem source_three {x y z : LP k I}
    (hx : x ∈ Weight.Pos k I W p) (hy : y ∈ Weight.Pos k I W q) (hz : z ∈ Weight.Pos k I W r) :
    Norm.poly k o (p+q) r (Norm.poly k o p q x y) z +
      Weight.χ k ((q-1)*(r-1)) • Norm.poly k o (p+r) q (Norm.poly k o p r x z) y +
      (Weight.χ k ((p-1)*(q-1)) * Weight.χ k ((p-1)*(r-1))) •
        Norm.poly k o (q+r) p (Norm.poly k o q r y z) x = 0 :=
  cyclic o _ _ _ _ _ _ (Weight.mem_space.mp hx).1 (Weight.mem_space.mp hy).1
    (Weight.mem_space.mp hz).1

#print axioms symmetric
#print axioms post_Q
#print axioms pre_Q
#print axioms Q_compatible
#print axioms unary_binary
#print axioms three
#print axioms source_three
end Shift
end

section
/-! The common selected signed chart, evaluated on cubic scalar inputs.
Here DR is used only through the two existing precise named consequences,
and CF only at the same invariant tensor identity. In particular there
is no separate A4/parity-square, angular vertex or first-map hypothesis. -/

theorem collapse_reflects (P : Palette k I) (N : Graph.Network P) (d : Bool)
    (h : (insertionBar (wt d P.g) (operations P N d)).comp
      (insertionBar (wt d P.g) (operations P N d)) = 0) :
    ParitySquare P N := by
  apply ext_word
  intro w
  have h₀ : collapse d P.g (word (k:=k) (plain w)) = word w := by
    rw [collapse_word,cross_plain,sign_zero,one_smul,plain_fst]
  have e := congrArg (collapse d P.g) (LinearMap.congr_fun h (word (plain w)))
  rw [LinearMap.comp_apply, LinearMap.zero_apply,map_zero,operations,
    N.grade.collapse_insert,N.grade.collapse_insert,h₀] at e
  simpa only [LinearMap.comp_apply,LinearMap.zero_apply] using e

theorem paired_square (P : Palette k I) (N : Graph.Network P)
    (large : 3*((Fintype.card I:ℤ)+1) < M) :
    MC P .even M (evenPoint P N) ↔ MC P .fixed M (oddPoint P N) := by
  rw [even_MC_iff P N large,odd_MC_iff P N large]
  exact ⟨fun h => N.grade.square true (collapse_reflects P N false h),
    fun h => N.grade.square false (collapse_reflects P N true h)⟩

namespace Shift
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
open Grid.Sym.Power.Slice.Indexed
open LinearRoof
universe z
variable {K : Type z} [Field K] [LinearOrder K]
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 2800000

variable (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
section
variable (hw : 1 < W)

theorem selected_first : ((Cubic.selected A o P).flow hw).SameFirst o :=
  Grid.same hw ((Cubic.selected A o P).certified W) ((Cubic.selected A o P).first W)

theorem selected_signed (hr : 1 ≤ r) :
    ∃ f : Chain (source k I W r) (target P .even (W:ℤ) r),
      Quasi f ∧ ∀ (p : ℤ) (x : Weight.space k I W (p+1) r),
        (f.app p x).val = eval ((Cubic.selected A o P).flow hw) [(p,x.val)] ∧
        (f.app p x).val = Cut.actualFirst P o W (p+1) x.val :=
  every_signed (selected_first A o P hw) hr

theorem selected_dg (s : Seven (augment (Configuration.raw A o P)) o) :
    ((Cubic.selected A o P).flow hw).DG o :=
  (Cubic.selected A o P).all_dg ((polynomial_iff A o P).mp ((seven_iff_A5 A o P).mp s)) hw

theorem selected_evaluation (hW : 3 < W) {f : MvPowerSeries I k}
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3) :
    evaluation ((Cubic.selected A o P).flow hw) (Weight.source f)
      (evenPoint P (((Cubic.selected A o P).geometry.family P).actual f)) := by
  have h := ((Weight.actual k o W).vertices _).mp (Weight.source_point o hW hf)
  exact (evaluation_iff _ h.1 _).mpr ((Cubic.selected A o P).vertex hw hf hW).symm

end
variable {A o P}
theorem selected_square (s : Seven (augment (Configuration.raw A o P)) o)
    (large : 3*((Fintype.card I:ℤ)+1) < (W:ℤ))
    {f : MvPowerSeries I k} (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3) :
    ParitySquare P (((Cubic.selected A o P).geometry.family P).actual f) := by
  have hW : 3 < W := by omega
  have h : 1 < W := by omega
  apply collapse_reflects P _ false
  apply (even_MC_iff P _ large).mp
  rw [← (Cubic.selected A o P).vertex h hf hW]
  exact ((Cubic.selected A o P).flow h).takes_direct
    (selected_dg A o P h s) (Weight.source_point o hW hf)

theorem selected_classes (s : Seven (augment (Configuration.raw A o P)) o)
    (dr : DR22 P o W) (strictDR : DRComponentInput k I)
    (large : 3*((Fintype.card I:ℤ)+1) < (W:ℤ))
    {f g : MvPowerSeries I k}
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (hg : g ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3) :
    Joined P .odd (W:ℤ)
      (oddPoint P (((Cubic.selected A o P).geometry.family P).actual f))
      (oddPoint P (((Cubic.selected A o P).geometry.family P).actual g)) ↔
      Quotient.mk (sourceEq o W k) ⟨Weight.source f,Weight.source_point o (by omega) hf⟩ =
      Quotient.mk _ ⟨Weight.source g,Weight.source_point o (by omega) hg⟩ := by
  have h : 1 < W := by omega
  have hW : 3 < W := by omega
  exact roof dr strictDR (selected_dg A o P h s) (selected_first A o P h) _ _ _ _ large
    (selected_square s large hf) (selected_square s large hg)
    (selected_evaluation A o P h hW hf) (selected_evaluation A o P h hW hg)

section
omit [CharZero k]

theorem preserves_points {x y : LP k I} (e : Weight.Connected o W x y) :
    Weight.Point o W x ↔ Weight.Point o W y := by
  induction e with
  | rel a b h => exact ⟨fun _ => h.some.finish,fun _ => h.some.start⟩
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ij => exact ih.trans ij

theorem lifts {x y : LP k I} (e : Weight.Connected o W x y)
    (hx : Weight.Point o W x) (hy : Weight.Point o W y) :
    Quotient.mk (sourceEq o W k) ⟨x,hx⟩ = Quotient.mk _ ⟨y,hy⟩ := by
  induction e with
  | rel a b h =>
    apply Quotient.sound
    change Relation.EqvGen (fun x y : Left o W k => Nonempty (Weight.Step o W x.val y.val))
      ⟨a,hx⟩ ⟨b,hy⟩
    exact .rel _ _ h
  | refl _ => rfl
  | symm _ _ _ ih => exact (ih hy hx).symm
  | trans _ _ _ h _ ih ij =>
    have hm := (preserves_points h).mp hx
    exact (ih hx hm).trans (ij hm hy)

theorem component_iff (x y : Left o W k) :
    Quotient.mk (sourceEq o W k) x = Quotient.mk _ y ↔ Weight.Connected o W x.val y.val :=
  ⟨fun e => connected (a:=x) (b:=y) (Quotient.exact e),fun e => lifts e x.property y.property⟩
end

theorem selected_components (s : Seven (augment (Configuration.raw A o P)) o)
    (dr : DR22 P o W) (strictDR : DRComponentInput k I)
    (large : 3*((Fintype.card I:ℤ)+1) < (W:ℤ))
    {f g : MvPowerSeries I k}
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (hg : g ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3) :
    Joined P .odd (W:ℤ)
      (oddPoint P (((Cubic.selected A o P).geometry.family P).actual f))
      (oddPoint P (((Cubic.selected A o P).geometry.family P).actual g)) ↔
      Weight.Connected o W (Weight.source f) (Weight.source g) :=
  (selected_classes s dr strictDR large hf hg).trans
    (component_iff (o:=o) (W:=W)
      ⟨Weight.source f,Weight.source_point o (by omega) hf⟩
      ⟨Weight.source g,Weight.source_point o (by omega) hg⟩)

theorem selected_contact {J : Type} [Fintype J] [DecidableEq J]
    (L : Unary.Strict (evenWeights k I) (evenWeights k J))
    (s : Seven (augment (Configuration.raw A o P)) o)
    (dr : DR22 P o W) (strictDR : DRComponentInput k I)
    (large : 3*((Fintype.card I:ℤ)+1) < (W:ℤ))
    {f : MvPowerSeries I k} {h : MvPowerSeries J k}
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (hh : h ∈ IsLocalRing.maximalIdeal (MvPowerSeries J k)^3)
    (path : Joined P .odd (W:ℤ)
      (oddPoint P (((Cubic.selected A o P).geometry.family P).actual f))
      (oddPoint P (((Cubic.selected A o P).geometry.family P).actual (normalized L h)))) :
    Polar.Contact f h :=
  manuscript_contact L (o:=o) (W:=W) (by omega)
    ((selected_components s dr strictDR large hf (normalized_order L hh)).mp path)

#print axioms preserves_points
#print axioms lifts
#print axioms component_iff
#print axioms selected_components
#print axioms selected_contact

#print axioms collapse_reflects
#print axioms paired_square
#print axioms selected_signed
#print axioms selected_dg
#print axioms selected_evaluation
#print axioms selected_square
#print axioms selected_classes
end Shift
end

end Stage
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
end

