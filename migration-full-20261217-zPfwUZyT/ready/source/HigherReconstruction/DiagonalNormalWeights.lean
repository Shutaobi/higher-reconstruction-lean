import HigherReconstruction.DiagonalNormalInputRange
import HigherReconstruction.DiagonalNormalCutApi
import HigherReconstruction.DiagonalNormalCutTaylor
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

/-- Exactly one weight and its literal product across the possible
exterior-degree changes. Degrees d here are the Lie degrees p+1. -/
def exactAt (M w α : ℤ) : Set ℤ := {δ | -M * δ + α = w}

def weightSource (k I : Type) [Field k] [Fintype I] [DecidableEq I] [CharZero k] (M w : ℤ) :
    Cochain k := assemble fun α => source k I α (exactAt M w α)

def weightTarget (k I : Type) [Field k] [Fintype I] [DecidableEq I] [CharZero k] (M w : ℤ) :
    Cochain k := assemble fun α => target k I α (exactAt M w α)

variable {M w : ℤ}

theorem target_weight_bound {f : Forms k I d}
    (hf : f ∈ targetPart k I α (exactAt M w α) d) (h : f n ≠ 0) :
    (M-(Fintype.card I:ℤ))*(n:ℤ) ≤ w+M*d :=
  weight_length hf.1 h (show d-(n:ℤ) ∈ exactAt M w α from Classical.byContradiction fun hn => h (hf.2 n hn))

theorem source_weight_bound {a : Cells k I d}
    (ha : a ∈ sourcePart k I α (exactAt M w α) d) (h : a n ≠ 0) :
    (M-(Fintype.card I:ℤ))*(n:ℤ) ≤ w+M*d := by
  obtain ⟨f,hf,_,rfl⟩ := lift_both ha
  apply target_weight_bound hf
  intro hn
  apply h
  apply Subtype.ext
  funext m
  rw [restrict_at,hn];rfl

def arities (I : Type) [Fintype I] (M w d : ℤ) : Finset ℕ :=
  range (((w+M*d)/(M-(Fintype.card I:ℤ))).toNat+1)

omit [DecidableEq I] in
theorem arities_of (hM : (Fintype.card I:ℤ) < M)
    (h : (M-(Fintype.card I:ℤ))*(n:ℤ) ≤ w+M*d) : n ∈ arities I M w d := by
  rw [mul_comm] at h
  have b := (Int.le_ediv_iff_mul_le (by omega : 0 < M-(Fintype.card I:ℤ))).mpr h
  rw [arities,mem_range]
  omega

theorem weight_finite (x : (weightSource k I M w).X d) (y : (weightTarget k I M w).X d)
    (hM : (Fintype.card I:ℤ) < M) (hn : n ∉ arities I M w d) (α : ℤ) :
    (x α).val n=0 ∧ (y α).val n=0 := by
  constructor
  · by_contra h
    exact hn (arities_of hM (source_weight_bound (x α).property h))
  · by_contra h
    exact hn (arities_of hM (target_weight_bound (y α).property h))

#print axioms target_weight_bound
#print axioms source_weight_bound
#print axioms weight_finite
end Cut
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

theorem source_possible {a : Cells k I d} (ha : a ∈ sourcePart k I α s d) (h : a n ≠ 0) :
    α ∈ possible I n := by
  obtain ⟨f,hf,_,rfl⟩ := lift_both ha
  apply change_bound hf.1
  intro hn
  apply h
  apply Subtype.ext
  funext m
  rw [restrict_at,hn];rfl

theorem tail_finite {M r : ℤ} (x : (tailSource k I M r).X d)
    (y : (tailTarget k I M r).X d) (h : α ∉ possible I n) :
    (x α).val n=0 ∧ (y α).val n=0 := by
  constructor
  · by_contra ne
    exact h (source_possible (d:=d) (α:=α) (s:=allowed M r α) (a:=(x α).val) (x α).property ne)
  · by_contra ne
    exact h (change_bound (d:=d) (α:=α) (f:=(y α).val) (y α).property.1 ne)

/-- A length-n component of a fixed δ complex has Lie degree δ+n−1.
Conversely only this length can appear there, including n=0. -/
theorem singleton_mask {δ : ℤ} (x : (source k I α {δ}).X d)
    (y : (target k I α {δ}).X d) (ne : d ≠ δ+(n:ℤ)) :
    x.val n=0 ∧ y.val n=0 := by
  have off : d-(n:ℤ) ∉ ({δ} : Set ℤ) := by rw [Set.mem_singleton_iff];omega
  exact ⟨x.property.2 n off,y.property.2 n off⟩

#print axioms source_possible
#print axioms tail_finite
#print axioms singleton_mask
end Cut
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

section General
variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n,Module k (V n)]
/-- The degreewise support condition of either chain space. There is no
implicit restricted product over weights. -/
structure Family (k : Type) [Field k] (V : ℕ → Type) [∀ n, AddCommGroup (V n)]
    [∀ n, Module k (V n)] (d : ℤ) where
  part : ℤ → Set ℤ → Submodule k (∀ n,V n)
  localAt : ℤ → ∀ n,V n → Prop
  tested : ∀ α s x, x ∈ part α s ↔ 
    (∀ n,localAt α n (x n)) ∧ ∀ n : ℕ, d-(n:ℤ) ∉ s → x n=0

namespace Family
variable (F : Family k V d) {M r : ℤ}

abbrev Tail (M r : ℤ) := ∀ α, ↥(F.part α (allowed M r α))
abbrev Block (M w : ℤ) := ∀ α, ↥(F.part α (exactAt M w α))
abbrev PiecesAt (M r : ℤ) := ∀ w : {w : ℤ // r≤w}, F.Block M w.val

def split (M r : ℤ) : F.Tail M r →ₗ[k] F.PiecesAt M r where
  toFun x w α := ⟨fun n =>
    if -M*(d-(n:ℤ))+α=w.val then (x α).val n else 0,by
      apply (F.tested _ _ _).mpr
      constructor
      · intro n;split
        · exact ((F.tested _ _ _).mp (x α).property).1 n
        · exact ((F.tested α (allowed M r α) 0).mp (Submodule.zero_mem _)).1 n
      · intro n hn;exact if_neg hn⟩
  map_add' x y := by
    funext w α
    apply Subtype.ext
    funext n
    change (if -M*(d-(n:ℤ))+α=w.val then (x α).val n + (y α).val n else 0) =
      (if -M*(d-(n:ℤ))+α=w.val then (x α).val n else 0) +
      (if -M*(d-(n:ℤ))+α=w.val then (y α).val n else 0)
    split <;> simp
  map_smul' a x := by
    funext w α
    apply Subtype.ext
    funext n
    change (if -M*(d-(n:ℤ))+α=w.val then a • (x α).val n else 0) =
      a • (if -M*(d-(n:ℤ))+α=w.val then (x α).val n else 0)
    split <;> simp

def gather (x : F.PiecesAt M r) : F.Tail M r := fun α => 
  ⟨fun n => if h : r≤ -M*(d-(n:ℤ))+α then (x ⟨_,h⟩ α).val n else 0,by
    apply (F.tested _ _ _).mpr
    constructor
    · intro n;split
      · rename_i h
        exact ((F.tested _ _ _).mp (x ⟨_,h⟩ α).property).1 n
      · exact ((F.tested α (allowed M r α) 0).mp (Submodule.zero_mem _)).1 n
    · intro n hn;exact dif_neg hn⟩

omit [CharZero k] in
theorem split_at (x : F.Tail M r) (w : {w : ℤ // r≤w}) (α : ℤ) (n : ℕ) :
    (F.split M r x w α).val n =
    if -M*(d-(n:ℤ))+α=w.val then (x α).val n else 0 := rfl

omit [CharZero k] in
theorem gather_at (x : F.PiecesAt M r) (α : ℤ) (n : ℕ) :
    (F.gather x α).val n =
    if h : r≤ -M*(d-(n:ℤ))+α then (x ⟨_,h⟩ α).val n else 0 := rfl

/-- Regroup by the unique w=−M(d−n)+α. The inverse is evaluation
at that index, not an infinite sum of chain components. -/
def regroup (M r : ℤ) : F.Tail M r ≃ₗ[k] F.PiecesAt M r where
  toLinearMap := F.split M r
  invFun := F.gather
  left_inv x := by
    funext α
    apply Subtype.ext
    funext n
    change (F.gather (F.split M r x) α).val n = (x α).val n
    rw [gather_at]
    split
    · rw [split_at,if_pos rfl]
    · rename_i h;exact (((F.tested _ _ _).mp (x α).property).2 n h).symm
  right_inv x := by
    funext w α
    apply Subtype.ext
    funext n
    change (F.split M r (F.gather x) w α).val n = (x w α).val n
    rw [split_at,gather_at]
    split
    · rename_i h
      have t : r≤ -M*(d-(n:ℤ))+α := h.symm ▸ w.property
      rw [dif_pos t,show (⟨_,t⟩ : {w : ℤ // r≤w}) = w from Subtype.ext h]
    · rename_i h;exact (((F.tested _ _ _).mp (x w α).property).2 n h).symm

#print axioms split
#print axioms regroup
end Family
end General
end Cut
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

def cellFamily (k I : Type) [Field k] [Fintype I] [DecidableEq I] [CharZero k] (d : ℤ) :
    Family k (fun n => ↥(cellFunction (regular (evenBar k I)) I n d)) d where
  part α s := sourcePart k I α s d
  localAt α n a := ∀ m : Cell I n, a.val m ∈ exteriorPart k I (α+n-(m.count none:ℤ))
  tested _ _ _ := Iff.rfl

def formFamily (k I : Type) [Field k] [Fintype I] [DecidableEq I] [CharZero k] (d : ℤ) :
    Family k (fun n => ↥(hom (large (evenBar k I) n) (regular (evenBar k I)) d)) d where
  part α s := targetPart k I α s d
  localAt α n f := ∀ ⦃q x⦄, x ∈ (exteriorBar k I).grade n q →
    f.val x ∈ (exteriorBar k I).G (α+n+q)
  tested _ _ _ := Iff.rfl

def remaining (F : ℤ → Cochain.{0,0} k) (r : ℤ) : Cochain k where
  X d := ∀ w : {w : ℤ // r≤w}, (F w.val).X d
  d d := {
    toFun x w := (F w.val).d d (x w)
    map_add' _ _ := funext fun w => map_add ((F w.val).d d) _ _
    map_smul' _ _ := funext fun w => map_smul ((F w.val).d d) _ _ }
  dd _ _ := funext fun w => (F w.val).dd _ _

def bySource (k I : Type) [Field k] [Fintype I] [DecidableEq I] [CharZero k] (M r : ℤ) :
    Chain (tailSource k I M r) (remaining (weightSource k I M) r) where
  app d := ((cellFamily k I d).regroup M r).toLinearMap
  comm d x := by
    have z : (tailSource k I M r).d d x = 0 := rfl
    rw [z,map_zero]
    rfl

theorem mask_diff (M w α : ℤ) (f g : Forms k I d)
    (e : ∀ n : ℕ, g n = if -M*(d-(n:ℤ))+α=w then f n else 0) (n : ℕ) :
    (ordinaryHH k I).d d g n =
      if -M*(d+1-(n:ℤ))+α=w then (ordinaryHH k I).d d f n else 0 := by
  cases n with
  | zero => split <;> rfl
  | succ n =>
    rw [show d+1-((n+1:ℕ):ℤ)=d-(n:ℤ) by omega]
    by_cases h : -M*(d-(n:ℤ))+α=w
    · rw [if_pos h]
      apply Subtype.ext
      apply LinearMap.ext
      intro z
      change parity k (d+1) • (g n).val ((normalized (evenBar k I)).D n z) =
        parity k (d+1) • (f n).val ((normalized (evenBar k I)).D n z)
      rw [e n,if_pos h]
    · rw [if_neg h]
      apply Subtype.ext
      apply LinearMap.ext
      intro z
      change parity k (d+1) • (g n).val ((normalized (evenBar k I)).D n z) = (0:Exterior k I)
      rw [e n,if_neg h];exact smul_zero _

def byTarget (k I : Type) [Field k] [Fintype I] [DecidableEq I] [CharZero k] (M r : ℤ) :
    Chain (tailTarget k I M r) (remaining (weightTarget k I M) r) where
  app d := ((formFamily k I d).regroup M r).toLinearMap
  comm d x := by
    funext w α
    apply Subtype.ext
    funext n
    let F := formFamily k I d
    let G := formFamily k I (d+1)
    exact (mask_diff M w.val α (x α).val (F.split M r x w α).val
      (F.split_at x w α) n).trans
        (G.split_at ((tailTarget k I M r).d d x) w α n).symm

theorem bySource_bijective (k I : Type) [Field k] [Fintype I] [DecidableEq I] [CharZero k]
    (M r d : ℤ) : Function.Bijective ((bySource k I M r).app d) :=
  ((cellFamily k I d).regroup M r).bijective

theorem byTarget_bijective (k I : Type) [Field k] [Fintype I] [DecidableEq I] [CharZero k]
    (M r d : ℤ) : Function.Bijective ((byTarget k I M r).app d) :=
  ((formFamily k I d).regroup M r).bijective

#print axioms byTarget
#print axioms bySource_bijective
#print axioms byTarget_bijective
end Cut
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

variable (B : Palette k I) (M w r : ℤ)

def weightFirst (M w : ℤ) : Chain (weightSource k I M w) (weightTarget k I M w) :=
  assembled (fun α => first B α (exactAt M w α))

theorem weight_quasi : Quasi (weightFirst B M w) :=
  assembled_quasi (f:=fun α => first B α (exactAt M w α))
    (fun α => first_quasi B α (exactAt M w α))

def productFirst : Chain (remaining (weightSource k I M) r) (remaining (weightTarget k I M) r) where
  app d := {
    toFun x w := (weightFirst B M w.val).app d (x w)
    map_add' _ _ := funext fun w => map_add ((weightFirst B M w.val).app d) _ _
    map_smul' _ _ := funext fun w => map_smul ((weightFirst B M w.val).app d) _ _ }
  comm _ _ := funext fun w => (weightFirst B M w.val).comm _ _

theorem product_quasi : Quasi (productFirst B M r) where
  lift := by
    intro d y hy
    have H (w : {w : ℤ // r≤w}) := (weight_quasi B M w.val).lift d (y w) (congrFun hy w)
    choose x hx b hb using H
    exact ⟨x,funext hx,b,funext hb⟩
  detect := by
    rintro d x hx ⟨z,hz⟩
    have H (w : {w : ℤ // r≤w}) := (weight_quasi B M w.val).detect d (x w)
      (congrFun hx w) ⟨z w,congrFun hz w⟩
    choose z hz using H
    exact ⟨z,funext hz⟩

theorem choice_at (x : Cells k I d) (n : ℕ) :
    words (regular (evenBar k I)) n d (chooseFirst B d x n) =
      CF.signedSection B d (x n) :=
  congrFun (read_choice B x) n

/-- Regrouping commutes with the actual CF representative, not just
its class, in every Lie degree. -/
theorem by_weight (d : ℤ) (x : (tailSource k I M r).X d) :
    (byTarget k I M r).app d ((tailFirst B M r).app d x) =
      (productFirst B M r).app d ((bySource k I M r).app d x) := by
  funext t α
  apply Subtype.ext
  funext n
  let G := cellFamily k I d
  let F := formFamily k I d
  change (F.split M r ((tailFirst B M r).app d x) t α).val n =
    chooseFirst B d (G.split M r x t α).val n
  refine (F.split_at ((tailFirst B M r).app d x) t α n).trans ?_
  change (if -M*(d-(n:ℤ))+α=t.val then chooseFirst B d (x α).val n else 0) =
    chooseFirst B d (G.split M r x t α).val n
  apply (words (regular (evenBar k I)) n d).injective
  rw [choice_at B (G.split M r x t α).val n,G.split_at x t α n]
  split
  · exact choice_at B (x α).val n
  · rw [map_zero,map_zero]

#print axioms weight_quasi
#print axioms product_quasi
#print axioms by_weight
end Cut
end Graded
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
