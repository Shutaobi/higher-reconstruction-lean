import HigherReconstruction.OddRoofOrigins
import HigherReconstruction.OddRoofPathFaces

/-! The two path homotopies have the correct grading on the product:
arity drops by one, both internal and exterior changes are unchanged.
This also proves preservation of the normalized submodule. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
variable (P : Palette k I)

abbrev Arrays (P : Palette k I) := Taylor.Co k (E P)

def H (p : ℤ) (i : Bool) : Module.End k (Arrays P) where
  toFun f w := J P p i (Twist.eps f) (word w)
  map_add' f h := by
    funext w
    change F P p i (Twist.epsL (f+h) _) = _
    rw [map_add,LinearMap.add_apply,map_add]
    rfl
  map_smul' c f := by
    funext w
    change F P p i (Twist.epsL (c • f) _) = _
    rw [map_smul,LinearMap.smul_apply,map_smul]
    rfl

theorem H_eval (p : ℤ) (i : Bool) (f : Arrays P) (w : List (E P)) :
    H P p i f w = F P p i (Twist.eps f (U P i (word w))) := rfl

theorem H_linear (p : ℤ) (i : Bool) (f : Arrays P) :
    Twist.eps (H P p i f) = J P p i (Twist.eps f) := by
  apply ext_word
  intro w
  rw [Twist.eps_word]
  rfl

def up {T : Type*} (i : Bool) (a : T × ℤ) : T × ℤ := (a.1,a.2 + bit i)

theorem F_origin {p : ℤ} {i : Bool} {x : A P} {a : E P} (h : a ∈ (F P p i x).support) :
    up i a ∈ x.support := by
  rw [F_eq] at h
  have ha := Finsupp.support_smul h
  cases i with
  | false =>
    change a ∈ ((dg₁ P).mul (letter₀ k (P.u,0)) x).support at ha
    rw [(odd_unit P).left] at ha
    rwa [show up false a = a by simp [up,bit]]
  | true =>
    change a ∈ ((innerUnit P).R x).support at ha
    rw [Finsupp.mem_support_iff,translate_coefficient] at ha
    exact Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul ha)

theorem H_origin {p : ℤ} {i : Bool} {f : Arrays P} {a : E P} {w : List (E P)}
    (h : a ∈ (H P p i f w).support) : ∃ l r, l ++ r = w ∧ up i a ∈ (f (marked P i l r)).support :=
  U_origin P (F_origin P (p:=p) (i:=i) (x:=Twist.eps f (U P i (word w))) h)

theorem H_normal {p : ℤ} {i : Bool} {f : Arrays P} (nf : norm (P.u,0) f) :
    norm (P.u,0) (H P p i f) := by
  intro w hw
  apply Finsupp.ext
  intro a
  by_contra ha
  obtain ⟨l,r,rfl,h⟩ := H_origin P (p:=p) (i:=i) (f:=f) (w:=w) (a:=a)
    (Finsupp.mem_support_iff.mpr ha)
  have hm : (P.u,0) ∈ marked P i l r := by
    rw [marked,List.mem_append,List.mem_cons]
    rw [List.mem_append] at hw
    exact hw.imp (labels_unit _ _) Or.inr
  rw [nf _ hm] at h
  simp at h

omit [CharZero k] in
theorem labels_ext (i : Bool) (w : List (E P)) :
    degree (exterior P) (labels i w) = degree (exterior P) w := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih =>
    rw [labels]
    change exterior P a + degree (exterior P) (labels (first i a) w) =
      exterior P a + degree (exterior P) w
    rw [ih]

omit [CharZero k] in
theorem labels_gr (i : Bool) (w : List (E P)) :
    degree (gr P) (labels i w) = degree (gr P) w + bit i - bit (lastState i w) := by
  induction w generalizing i with
  | nil => rw [lastState,labels]; omega
  | cons a w ih =>
    rw [labels,lastState]
    change gr P (adjusted i (first i a) a) + degree (gr P) (labels (first i a) w) =
      (gr P a + degree (gr P) w) + bit i - bit (lastState (first i a) w)
    rw [adjusted_grade,ih]
    omega

theorem mark_gr (i : Bool) (l r : List (E P)) :
    degree (gr P) (marked P i l r) = degree (gr P) (l++r)+bit i-1 := by
  rw [marked,degree_append,degree_append,labels_gr]
  have e : gr P (P.u,bit (lastState i l)) = bit (lastState i l)-1 := by
    simp only [gr,wt,step,one_mul,P.unit_grade]
    omega
  change _ + (gr P (P.u,bit (lastState i l)) + degree (gr P) r) = _
  rw [e]
  omega

omit [CharZero k] in
theorem up_gr (i : Bool) (a : E P) : gr P (up i a) = gr P a + bit i := by
  simp only [gr,up,wt,step,one_mul]
  omega

theorem H_grade {p : ℤ} {i : Bool} {f : Arrays P} (gf : ArrayGraded (gr P) p f) :
    ArrayGraded (gr P) (p-1) (H P p i f) := by
  intro w a ha
  obtain ⟨l,r,rfl,h⟩ := H_origin P ha
  have e := gf _ _ h
  rw [up_gr,mark_gr] at e
  omega

theorem H_mem {p : ℤ} {i : Bool} {f : Arrays P} (hf : f ∈ oddC P p) :
    H P p i f ∈ oddC P (p-1) := ⟨H_normal P hf.1,H_grade P hf.2⟩

omit [CharZero k] in
theorem int_gr (w : List (E P)) :
    degree (internal P true) w = degree (gr P) w + w.length := by
  induction w with
  | nil => simp [degree]
  | cons a w ih =>
    change (gr P a + 1) + degree (internal P true) w =
      (gr P a + degree (gr P) w) + ((a::w).length : ℤ)
    rw [ih,List.length_cons,Nat.cast_succ]
    omega

theorem same (i : Bool) (l r : List (E P)) (a : E P) :
    changeInt P true (marked P i l r) (up i a) = changeInt P true (l++r) a ∧
    changeExt P (marked P i l r) (up i a) = changeExt P (l++r) a := by
  constructor
  · rw [changeInt,changeInt,int_gr,int_gr,mark_gr,marked,List.length_append,
      List.length_append,List.length_cons,length_labels]
    change gr P (up i a) + 1 - _ = gr P a + 1 - _
    rw [up_gr]
    omega
  · rw [changeExt,changeExt,marked,degree_append,degree_append,labels_ext]
    change exterior P a - (_ + (exterior P (P.u,bit (lastState i l)) + degree (exterior P) r)) = _
    rw [show exterior P (P.u,bit (lastState i l)) = 0 by simp [exterior,P.size_unit],zero_add]

theorem H_filtered {p M s : ℤ} {i : Bool} {f : Arrays P} (hf : Taylor.Filtered P M s true f) :
    Taylor.Filtered P M s true (H P p i f) := by
  intro w a ha
  obtain ⟨l,r,rfl,h⟩ := H_origin P ha
  have e := hf _ _ h
  rw [weight,(same P i l r a).1,(same P i l r a).2] at e
  exact e

theorem H_sector {p b c : ℤ} {n : ℕ} {i : Bool} {f : Arrays P} (hf : Sector P (n+1) b c f) :
    Sector P n b c (H P p i f) := by
  intro w a ha
  obtain ⟨l,r,rfl,h⟩ := H_origin P ha
  have e := hf _ _ h
  rw [(same P i l r a).1,(same P i l r a).2,marked,List.length_append,
    List.length_cons,length_labels] at e
  exact ⟨by rw [List.length_append];omega,e.2⟩

#print axioms H_origin
#print axioms H_normal
#print axioms H_grade
#print axioms H_mem
#print axioms H_filtered
#print axioms H_sector
end Prism
end Taylor
end HigherReconstruction.OddRoof
