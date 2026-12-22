import HigherReconstruction.HHBarWindowKernel

/-!
# §4: all operations involving an input in the new kernel

Coordinates use suspension q=−n−1. A nonzero operation containing
a letter of that weight can have only one other input, in weight −1.
Both signs and both A-actions below use the actual suspended product.
-/
namespace HigherReconstruction.HHBarMap.DGSide
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u

variable {k A R Q S T X Y : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  {M : Model k A R} {P : DGSide M Q} {U : RightAct k R S}


variable {B : Type u} {E : Model k B R}

variable (P) (c : ℤ)

open HigherReconstruction.BarStageRestriction

variable (t : Transition E M)


open HigherReconstruction.HHPrimitive
variable {c} {b q r s : ℤ} {I J K : Type u}
  {N : Model k I R} {L : Model k J R} {O : Model k K R}
  (w : Window E N q) (v : Window E L r) (z : Window E O s)


open HigherReconstruction.BarBianchi HigherReconstruction.BarConcreteLifting
variable (E) (m : ∀ a, E.m [a] = 0) (hq : q ≤ -1) (hr : r ≤ -1) (hn : q+1 ≤ -1)


open HigherReconstruction.BarNormalizedDefect

theorem degree_mem_length (g : B → ℤ) (neg : ∀ a, g a ≤ -1)
    {l : List B} {a : B} (ha : a ∈ l) :
    degree g l ≤ g a - (l.length : ℤ) + 1 := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    change g b + degree g l ≤ g a - ((l.length+1 : ℕ) : ℤ) + 1
    rcases List.mem_cons.mp ha with e|mem
    · subst b
      have d := degree_le_length g neg l
      omega
    · have d := ih mem
      have n := neg b
      omega

include m in
theorem bottom_operation (bottom : ∀ i, q ≤ E.g i)
    (l : List B) (a : B) (ha : E.g a = q) (occurs : a ∈ l) (nz : E.m l ≠ 0) :
    (∃ b, E.g b = -1 ∧ l = [a,b]) ∨ (∃ b, E.g b = -1 ∧ l = [b,a]) := by
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr nz
  have eq := E.grade l (List.ne_nil_of_mem occurs) i hi
  have bound := bottom i
  have wt := degree_mem_length E.g E.nonpos occurs
  have short : l.length ≤ 2 := by omega
  match l with
  | [] => simp at occurs
  | [x] => exact (nz (m x)).elim
  | [x,y] =>
    simp only [degree,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at eq
    rcases List.mem_cons.mp occurs with he|he
    · subst x
      have n := E.nonpos y
      exact .inl ⟨y,by omega,rfl⟩
    · have e := List.mem_singleton.mp he
      subst y
      have n := E.nonpos x
      exact .inr ⟨x,by omega,rfl⟩
  | _::_::_::_ => simp at short

theorem cut_kernel_operations (l : List (Cut.Index E.g q)) (a : Cut.Index E.g q)
    (ha : E.g a.val = q) (occurs : a ∈ l) (nz : (Cut.model E m hq).m l ≠ 0) :
    (∃ b : Cut.Index E.g q, E.g b.val = -1 ∧ l = [a,b]) ∨
    (∃ b : Cut.Index E.g q, E.g b.val = -1 ∧ l = [b,a]) :=
  bottom_operation (Cut.model E m hq) (Cut.minimal E m hq) (Cut.bottom E m hq)
    l a ha occurs nz

variable [Module (Env k R) (Top k E.g q)] [IsScalarTower k (Env k R) (Top k E.g q)]
  (src : SourceActions E q)

include src in
theorem cutKernel_left (b : Cut.Index E.g q) (hb : E.g b.val = -1) (x : Top k E.g q) :
    targetPair (Cut.model E m hq).g (Cut.model E m hq).m (Finsupp.single b 1)
      (cutKernelIso E m hq hn x).val =
    (cutKernelIso E m hq hn ((actions k R (Top k E.g q)).left
      ((Cut.model E m hq).proj (Finsupp.single b 1)) x)).val := by
  have bin := unary_product m (Cut.minimal E m hq) (Cut.projection E m hq).grade
    (Cut.projection E m hq).amap
  change ∀ x y, unary (Cut.down k E.g q) (targetPair E.g E.m x y) =
    targetPair (Cut.model E m hq).g (Cut.model E m hq).m (unary (Cut.down k E.g q) x)
      (unary (Cut.down k E.g q) y) at bin
  rw [cutKernelIso_val,cutKernelIso_val,Cut.proj_single,← src.left b.val hb,
    bin,Cut.down_unit]

include src in
theorem cutKernel_right (b : Cut.Index E.g q) (hb : E.g b.val = -1) (x : Top k E.g q) :
    targetPair (Cut.model E m hq).g (Cut.model E m hq).m (cutKernelIso E m hq hn x).val
      (Finsupp.single b 1) =
    (cutKernelIso E m hq hn ((actions k R (Top k E.g q)).right
      ((Cut.model E m hq).proj (Finsupp.single b 1)) x)).val := by
  have bin := unary_product m (Cut.minimal E m hq) (Cut.projection E m hq).grade
    (Cut.projection E m hq).amap
  change ∀ x y, unary (Cut.down k E.g q) (targetPair E.g E.m x y) =
    targetPair (Cut.model E m hq).g (Cut.model E m hq).m (unary (Cut.down k E.g q) x)
      (unary (Cut.down k E.g q) y) at bin
  rw [cutKernelIso_val,cutKernelIso_val,Cut.proj_single,← src.right b.val hb,
    bin,Cut.down_unit]

#print axioms cut_kernel_operations
#print axioms cutKernel_left
#print axioms cutKernel_right
end HigherReconstruction.HHBarMap.DGSide


