import HigherReconstruction.DiagonalNormalExterior
import HigherReconstruction.DiagonalNormalHomogeneous
import HigherReconstruction.DiagonalNormalProject
import HigherReconstruction.DiagonalNormalFiltered
/-! Graded normalized bar resolution of the ordinary diagonal.
All outer tensors are unrotated; k-linear maps are not required to be continuous. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open scoped TensorProduct
open Finset HigherReconstruction.ContactFormal.OddLaurent
    HigherReconstruction.ContactFormal.BarAdjacent
variable {k A : Type} [Field k] [Ring A] [Algebra k A] {n : ℕ}
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 125000

open HigherReconstruction.ContactFormal.HKR
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
variable {I : Type} [Fintype I] [DecidableEq I] [CharZero k]

namespace Small
variable {p q r t : ℤ}

/-- Exterior order on the *whole* free divided module. Over the two
outside coefficients the word m contributes exactly minus its number
of Laurent letters to the suspended exterior order. -/
def order (k I : Type) [Field k] [Fintype I] [DecidableEq I] [CharZero k]
    (n : ℕ) (p : ℤ) : Submodule k (ModuleAt k I n) :=
  ((exteriorBar k I).grade n p).comap (shuffle k I n)

theorem order_axis (c : Option I) :
    axis k c ∈ (exteriorBar k I).G (-(if c=none then 1 else 0)+1) := by
  cases c with
  | none =>
    rw [if_pos rfl,neg_add_cancel]
    exact HigherReconstruction.Characteristic.K.HExt.Unary.scalars (period k 1)
  | some i =>
    rw [if_neg (by simp),neg_zero,zero_add]
    exact letter_exact i

theorem single_order (m : Cell I n) {a b : Exterior k I}
    (ha : a ∈ (exteriorBar k I).G r) (hb : b ∈ (exteriorBar k I).G t)
    (eq : r-(m.count none:ℤ)+t=p) : single m a b ∈ order k I n p := by
  change compare (axis k) n (single m a b) ∈ (exteriorBar k I).grade n p
  rw [compare_single,← outerSlot_apply,divided,map_smul,map_sum]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun π _ => ?_)
  let g (i : Fin n) : ℤ := if (m.word ∘ π) i = none then 1 else 0
  refine (exteriorBar k I).atom (v:=axis k ∘ m.word ∘ π) (e:=fun i => -g i + 1) ha
    (fun i => order_axis (m.word (π i))) hb ?_
  have e : width (fun i => -g i + 1) = -(m.count none:ℤ) := by
    simp only [width,add_sub_cancel_right,g,sum_neg_distrib]
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    change -(countColor (m.word ∘ π) none : ℤ) = _
    rw [countColor_rename,m.card]
  rw [e,← sub_eq_add_neg,eq]

theorem divided_order (m : Cell I n) :
    outer 1 (divided m.word (axis k)) 1 ∈ (exteriorBar k I).grade n (-(m.count none:ℤ)) := by
  have h := single_order m (exteriorBar k I).unit (exteriorBar k I).unit
    (show 0-(m.count none:ℤ)+0 = -(m.count none:ℤ) by omega)
  change compare (axis k) n (single m 1 1) ∈ (exteriorBar k I).grade n (-(m.count none:ℤ)) at h
  rwa [compare_single] at h

theorem order_exhaustive (n : ℕ) : (⨆ p, order k I n p) = ⊤ := by
  refine top_unique fun z _ => all_single ?_ z
  intro m x y
  refine (exteriorBar k I).all (fun a => single m a y ∈ ⨆ p,order k I n p) x ?_ ?_ ?_
  · intro r a ha
    refine (exteriorBar k I).all (fun b => single m a b ∈ ⨆ p,order k I n p) y ?_ ?_ ?_
    · intro s b hb;exact (le_iSup (order k I n) _) (single_order m ha hb rfl)
    · simp [single]
    · intro b c hb hc;rw [← unit_single,TensorProduct.tmul_add,map_add];exact Submodule.add_mem _ hb hc
  · simp [single]
  · intro a b ha hb;rw [← unit_single,TensorProduct.add_tmul,map_add];exact Submodule.add_mem _ ha hb

theorem derivative_order {z : ModuleAt k I (n+1)}
    (h : z ∈ order k I (n+1) p) (eq : p+1=q) :
    derivative k I n z ∈ order k I n q := by
  change shuffle k I n (derivative k I n z) ∈ (exteriorBar k I).grade n q
  rw [← shuffle_d,same_sign]
  exact (exteriorBar k I).delta_grade h eq

theorem shuffle_both {z : ModuleAt k I n} (h : z ∈ grade (evenBar k I) n p)
    (v : z ∈ order k I n q) :
    shuffle k I n z ∈ (evenBar k I).grade n p ⊓ (exteriorBar k I).grade n q :=
  ⟨shuffle_mem h,v⟩

#print axioms single_order
#print axioms divided_order
#print axioms order_exhaustive
#print axioms derivative_order
#print axioms shuffle_both
end Small
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
/-! Graded normalized bar resolution of the ordinary diagonal.
All outer tensors are unrotated; k-linear maps are not required to be continuous. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open scoped TensorProduct
open Finset HigherReconstruction.ContactFormal.OddLaurent
    HigherReconstruction.ContactFormal.BarAdjacent
variable {k A : Type} [Field k] [Ring A] [Algebra k A] {n : ℕ}
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 125000

namespace Graded
variable {P : Pieces k A} {X Y Z W : Type}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z] [AddCommGroup W] [Module k W]
    {d e p r t : ℤ}

open Components
variable {Q : Pieces k A} {α : ℤ}

theorem reverse_joint (a : Joint P.G Q.G) : Joint Q.G P.G := by
  intro p x hx
  suffices extract Q.direct p x ∈ ⨆ q,Q.G p ⊓ P.G q by
    rwa [extract_at _ _ hx,if_pos rfl] at this
  refine P.all (fun z => extract Q.direct p z ∈ ⨆ q,Q.G p ⊓ P.G q) x ?_ ?_ ?_
  · intro q z hz
    exact (le_iSup (fun i => Q.G p ⊓ P.G i) q) 
      ⟨extract_mem _ _ _,a.extract_mem hz Q.direct _⟩
  · simp
  · intro u v hu hv;rw [map_add];exact Submodule.add_mem _ hu hv

theorem width_sum (e : Fin n → ℤ) : width e = (∑ i, e i) - (n:ℤ) := by
  simp [width,sum_sub_distrib]

def WordChange (Q : Pieces k A) (α : ℤ) (w : WordArray (regular P) d) : Prop :=
  ∀ (n : ℕ) (e : Fin n → ℤ) (v : Fin n → A), (∀ i, v i ∈ Q.G (e i)) →
    (w n).val (letterTensor v) ∈ Q.G (α + ∑ i,e i)

theorem EMap.on_term {f : Outer k A n →ₗ[k] A} (hf : EMap (large P n) (regular P) d f)
    {z : A} (hz : z ∈ P.G r) (v : Fin n → A) (b : A) :
    f (term z v b) = parity k (d*r) • (z*(f (outer 1 (letterTensor v) 1)*b)) := by
  unfold term
  rw [← large_pure P,hf.left hz,hf.right]
  rfl

theorem change_words (h : Joint P.G Q.G) (f : Full P d) :
    HasChange Q α f ↔ WordChange Q α (readLarge (regular P) d f) := by
  constructor
  · intro hf n e v hv
    rw [readLarge_at]
    have hw : term 1 v 1 ∈ Q.grade n (width e) := Q.atom Q.unit hv Q.unit (by simp)
    have L := hf n hw
    rw [width_sum,show α+n+((∑ i,e i) - (n:ℤ))=α+∑ i,e i by omega] at L
    exact L
  · intro hw n r x hx
    refine Q.byAtom (f n).val _ hx ?_
    intro a v b i e j ha hv hb he
    have ht := hw n e v hv
    rw [readLarge_at] at ht
    rw [width_sum] at he
    refine (reverse_joint h).all ha
      (fun z => (f n).val (term z v b) ∈ Q.G (α+n+r)) ?_ ?_ ?_
    · intro q z hz gz
      have hf : EMap (large P n) (regular P) d (f n).val := Complex.atLength f n
      have eq : (f n).val (term z v b) = parity k (d*q) •
          (z*((f n).val (outer 1 (letterTensor v) 1)*b)) := hf.on_term gz v b
      rw [eq]
      rw [show α+n+r = i+((α + ∑ x,e x)+j) by omega]
      exact Submodule.smul_mem _ _ (Q.times hz (Q.times ht hb))
    · simp [term,outer]
    · intro u w hu hw';rw [term,outer,TensorProduct.add_tmul,map_add]
      exact Submodule.add_mem _ hu hw'

theorem change_slice_word (h : Joint P.G Q.G) (α : ℤ) (f : Full P d) 
    (e : Fin n → ℤ) (v : Fin n → A) (hv : ∀ i, v i ∈ Q.G (e i)) :
    (readLarge (regular P) d (sliceAt h α f) n).val (letterTensor v) =
      extract Q.direct (α+∑ i,e i) ((readLarge (regular P) d f n).val (letterTensor v)) := by
  have hw : term 1 v 1 ∈ Q.grade n (width e) := Q.atom Q.unit hv Q.unit (by simp)
  rw [readLarge_at,readLarge_at]
  change (sliceAt h α f n).val (term 1 v 1) = _
  rw [slice_homogeneous h α f hw,width_sum,
    show α+n+((∑ i,e i) - (n:ℤ))=α+∑ i,e i by omega]

#print axioms reverse_joint
#print axioms change_words
#print axioms change_slice_word
end Graded
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
/-! Graded normalized bar resolution of the ordinary diagonal.
All outer tensors are unrotated; k-linear maps are not required to be continuous. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open scoped TensorProduct
open Finset HigherReconstruction.ContactFormal.OddLaurent
    HigherReconstruction.ContactFormal.BarAdjacent
variable {k A : Type} [Field k] [Ring A] [Algebra k A] {n : ℕ}
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 125000

namespace Graded
variable {P : Pieces k A} {X Y Z W : Type}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z] [AddCommGroup W] [Module k W]
    {d e p r t : ℤ}

/- The mask at fixed suspended degree d records allowed internal
shifts d−n. Thus fixed internal degree δ uses the singleton {δ};
an arity tail r≤n at degree d uses {δ | δ≤d−r}. -/
namespace Complex
variable {C T : Complex P} {N : Bimodule P Y}

def Mask (s : Set ℤ) (f : C.Co N d) : Prop :=
  ∀ n : ℕ, d-(n:ℤ) ∉ s → f n = 0

theorem Mask.pull {x : T.Co N d} {s : Set ℤ} (h : Mask s x) (a : Arrow C T) :
    Mask s (a.pull N d x) := fun n hn => a.pull_at_zero (h n hn)

theorem Mask.diff {x : C.Co N d} {s : Set ℤ} (h : Mask s x) (eq : d+1=e) :
    Mask s (C.differential N eq x) := by
  intro n hn
  cases n with
  | zero => rfl
  | succ n =>
    rw [show e-((n+1:ℕ):ℤ)=d-n by omega] at hn
    apply Subtype.ext
    apply LinearMap.ext
    intro z
    rw [upper eq x,h n hn]
    exact smul_zero _

theorem Mask.dual {f g : Arrow C T} {x : T.Co N d} {s : Set ℤ} (h : Mask s x)
    (q : Homotopy f g) (eq : e+1=d) :
    Mask s (q.dual N eq x) := by
  intro n hn
  rw [show e-(n:ℤ)=d-((n+1:ℕ):ℤ) by omega] at hn
  apply Subtype.ext
  apply LinearMap.ext
  intro z
  rw [q.dual_at eq x,h (n+1) hn]
  exact smul_zero _

theorem Mask.neg {x : T.Co N d} {s : Set ℤ} (h : Mask s x) : Mask s (-x) := by
  intro n hn
  rw [Pi.neg_apply,h n hn,neg_zero]

theorem Mask.slice {Q : Pieces k A} {f : Full P d} {s : Set ℤ} (h : Mask s f)
    (a : Components.Joint P.G Q.G) (α : ℤ) : Mask s (sliceAt a α f) :=
  fun n hn => slice_at_zero a α (h n hn)

/-- The explicit signed homotopy supplies the primitive one arity lower.
No new internal weights need to be introduced. -/
theorem Arrow.masked_primitive (a : Arrow C T) {s : Set ℤ} (x : T.Co N d)
    (hx : T.differential N (rfl : d+1=d+1) x=0) (h : Mask s x)
    (zero : a.pull N d x = 0) (eq : e+1=d) :
    ∃ y : T.Co N e, Mask s y ∧ T.differential N eq y = x := by
  refine ⟨-a.inverse.right.dual N eq x,(h.dual a.inverse.right eq).neg,?_⟩
  have t := a.inverse.right.closed_eq eq rfl hx
  change a.inverse.back.pull N _ (a.pull N _ x) - x = _ at t
  rw [map_neg,← t,zero,map_zero,zero_sub,neg_neg]

#print axioms Mask.diff
#print axioms Mask.dual
#print axioms Arrow.masked_primitive
end Complex

theorem change_diff {Q : Pieces k A} {α : ℤ} {f : Full P d}
    (a : Components.Joint P.G Q.G) (s : P.sign = Q.sign)
    (hf : HasChange Q α f) (eq : d+1=e) :
    HasChange Q α ((normalized P).differential (regular P) eq f) := by
  have t := slice_pure a α ((normalized P).differential (regular P) eq f)
  rwa [slice_diff a s,slice_fixed a hf] at t

theorem slice_zero {Q : Pieces k A} (a : Components.Joint P.G Q.G) (α d : ℤ) :
    sliceAt a α (0 : Full P d) = 0 := map_zero (slice a α d)

theorem slice_closed {Q : Pieces k A} {f : Full P d}
    (a : Components.Joint P.G Q.G) (s : P.sign = Q.sign) (α : ℤ)
    (hf : (normalized P).differential (regular P) (rfl : d+1=d+1) f=0) :
    (normalized P).differential (regular P) (rfl : d+1=d+1) (sliceAt a α f)=0 := by
  rw [← slice_diff a s,hf,slice_zero]

#print axioms change_diff
#print axioms slice_closed
end Graded
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
/-! Graded normalized bar resolution of the ordinary diagonal.
All outer tensors are unrotated; k-linear maps are not required to be continuous. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open scoped TensorProduct
open Finset HigherReconstruction.ContactFormal.OddLaurent
    HigherReconstruction.ContactFormal.BarAdjacent
variable {k A : Type} [Field k] [Ring A] [Algebra k A] {n : ℕ}
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 125000

namespace Graded
variable {P : Pieces k A} {X Y Z W : Type}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z] [AddCommGroup W] [Module k W]
    {d e p r t : ℤ}

open HigherReconstruction.ContactFormal.HKR
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
variable {I : Type} [Fintype I] [DecidableEq I] [CharZero k]

open Small HigherReconstruction.DiagonalTower
namespace Cut
variable {α : ℤ} {s : Set ℤ}

abbrev Forms (k I : Type) [Field k] [Fintype I] [DecidableEq I] [CharZero k] (d : ℤ) :=
  Full (evenBar k I) d

abbrev Cells (k I : Type) [Field k] [Fintype I] [DecidableEq I] [CharZero k] (d : ℤ) :=
  CellArray (regular (evenBar k I)) I d

def targetPart (k I : Type) [Field k] [Fintype I] [DecidableEq I] [CharZero k]
    (α : ℤ) (s : Set ℤ) (d : ℤ) : Submodule k (Forms k I d) where
  carrier := {f | HasChange (exteriorBar k I) α f ∧ Complex.Mask s f}
  zero_mem' := ⟨fun _ _ _ _ => Submodule.zero_mem _,fun _ _ => rfl⟩
  add_mem' := by
    intro f g hf hg
    refine ⟨?_,?_⟩
    · intro n r x hx;exact Submodule.add_mem _ (hf.1 n hx) (hg.1 n hx)
    · intro n hn;rw [Pi.add_apply,hf.2 n hn,hg.2 n hn,zero_add]
  smul_mem' := by
    intro r f hf
    refine ⟨?_,?_⟩
    · intro n q x hx;exact Submodule.smul_mem _ r (hf.1 n hx)
    · intro n hn;rw [Pi.smul_apply,hf.2 n hn,smul_zero]

def sourcePart (k I : Type) [Field k] [Fintype I] [DecidableEq I] [CharZero k]
    (α : ℤ) (s : Set ℤ) (d : ℤ) : Submodule k (Cells k I d) where
  carrier := {a | (∀ (n : ℕ) (m : Cell I n),
      (a n).val m ∈ (exteriorBar k I).G (α+n-(m.count none:ℤ))) ∧
    ∀ (n : ℕ), d-(n:ℤ) ∉ s → a n=0}
  zero_mem' := ⟨fun _ _ => Submodule.zero_mem _,fun _ _ => rfl⟩
  add_mem' := by
    intro f g hf hg
    refine ⟨?_,?_⟩
    · intro n m;exact Submodule.add_mem _ (hf.1 n m) (hg.1 n m)
    · intro n hn;rw [Pi.add_apply,hf.2 n hn,hg.2 n hn,zero_add]
  smul_mem' := by
    intro r f hf
    refine ⟨?_,?_⟩
    · intro n m;exact Submodule.smul_mem _ r (hf.1 n m)
    · intro n hn;rw [Pi.smul_apply,hf.2 n hn,smul_zero]

def target (k I : Type) [Field k] [Fintype I] [DecidableEq I] [CharZero k]
    (α : ℤ) (s : Set ℤ) : Cochain k where
  X d := targetPart k I α s d
  d d := ((ordinaryHH k I).d d).restrict (p:=targetPart k I α s d)
    (q:=targetPart k I α s (d+1)) (fun _ hf =>
      ⟨change_diff simultaneous same_sign hf.1 rfl,hf.2.diff rfl⟩)
  dd d x := Subtype.ext ((ordinaryHH k I).dd d x.val)

def source (k I : Type) [Field k] [Fintype I] [DecidableEq I] [CharZero k]
    (α : ℤ) (s : Set ℤ) : Cochain k where
  X d := sourcePart k I α s d
  d _ := 0
  dd _ _ := rfl

def restrict (k I : Type) [Field k] [Fintype I] [DecidableEq I] [CharZero k]
    (d : ℤ) : Forms k I d →ₗ[k] Cells k I d :=
  (readSmall (regular (evenBar k I)) d).toLinearMap.comp
    ((comparison k I).pull (regular (evenBar k I)) d)

theorem restrict_at (f : Forms k I d) (n : ℕ) (m : Cell I n) :
    (restrict k I d f n).val m = (f n).val (outer 1 (divided m.word (axis k)) 1) :=
  comparison_at f n m

theorem restrict_slice (f : Forms k I d) (α : ℤ) (n : ℕ) (m : Cell I n) :
    (restrict k I d (sliceAt simultaneous α f) n).val m =
      Components.extract (exteriorBar k I).direct (α+n-(m.count none:ℤ))
        ((restrict k I d f n).val m) := by
  rw [restrict_at,restrict_at,slice_homogeneous simultaneous α f (divided_order m),sub_eq_add_neg]

theorem restrict_both {f : Forms k I d} (h : f ∈ targetPart k I α s d) :
    restrict k I d f ∈ sourcePart k I α s d := by
  constructor
  · intro n m
    rw [restrict_at,sub_eq_add_neg]
    exact h.1 n (divided_order m)
  · intro n hn
    apply Subtype.ext
    funext m
    rw [restrict_at,h.2 n hn];rfl

theorem restrict_diff (f : Forms k I d) :
    restrict k I (d+1) ((ordinaryHH k I).d d f) = 0 := by
  let N := regular (evenBar k I)
  change readSmall N (d+1) ((comparison k I).pull N (d+1)
    ((normalized (evenBar k I)).differential N rfl f)) = 0
  rw [← Complex.Arrow.pull_diff]
  rw [show (dividedComplex k I).differential N (rfl : d+1=d+1)
    ((comparison k I).pull N d f)=0 from silent k I d _,map_zero]

def restriction (k I : Type) [Field k] [Fintype I] [DecidableEq I] [CharZero k]
    (α : ℤ) (s : Set ℤ) : Chain (target k I α s) (source k I α s) where
  app d := (restrict k I d).restrict (p:=targetPart k I α s d)
    (q:=sourcePart k I α s d) (fun _ hf => restrict_both hf)
  comm _ x := Subtype.ext (restrict_diff x.val).symm

#print axioms target
#print axioms restrict_slice
#print axioms restrict_both
#print axioms restriction
end Cut
end Graded
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
