import HigherReconstruction.BarDesuspension

/-! Taylor coordinates of unrestricted algebraic cochains. Input words
are words in a homogeneous basis of the whole graded algebra INCLUDING
the unit. A cochain is not required to have finite support on input
words. Each value has finite support. Empty blocks are allowed: this
definition keeps 0-cochains and permits several 0-insertions. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
variable {k A B C : Type*} [Field k]
set_option maxHeartbeats 450000

abbrev Co (k A : Type*) [Field k] := List A → Letters k A
abbrev Op (k A : Type*) [Field k] := ℤ × Co k A

def norm (u : A) (f : Co k A) := ∀ w, u ∈ w → f w = 0

def allCuts (w : List A) : List (List A × List A × List A) :=
  (splits w).flatMap fun ls => (splits ls.2).map fun mr => (ls.1,mr.1,mr.2)

theorem splits_map (φ : A → B) (w : List A) :
    splits (w.map φ) = (splits w).map fun lr => (lr.1.map φ,lr.2.map φ) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.map_cons,splits,splits,ih,List.map_cons,List.map_map,List.map_map]
    rfl

theorem cuts_map (φ : A → B) (w : List A) :
    allCuts (w.map φ) =
      (allCuts w).map fun c => (c.1.map φ,c.2.1.map φ,c.2.2.map φ) := by
  rw [allCuts,allCuts,splits_map,List.flatMap_map,List.map_flatMap]
  apply List.flatMap_congr
  rintro ⟨l,r⟩ _
  simp only [splits_map,List.map_map]
  rfl

theorem cuts_eq {w l m r : List A} (h : (l,m,r) ∈ allCuts w) : l ++ (m ++ r) = w := by
  obtain ⟨⟨a,s⟩,h₁,h₂⟩ := List.mem_flatMap.mp h
  obtain ⟨⟨b,c⟩,h₃,h₄⟩ := List.mem_map.mp h₂
  obtain ⟨rfl,e⟩ := Prod.mk.inj h₄
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  rw [mem_splits.mp h₃,mem_splits.mp h₁]

/-- A simultaneous brace from left to right. d is the total suspended
degree of ORIGINAL inputs passed so far, not that of the inserted results.
Every split allows an empty middle block; after one insertion, all later
ones are made only in the untouched suffix. -/
def aux (g : A → ℤ) : List (Op k A) → ℤ → Co k A → Co k A
  | [], _, f => f
  | (q,h) :: hs, d, f => fun w =>
      ((allCuts w).map fun c =>
        koszulSign k (q*(d+degree g c.1)) •
          Finsupp.linearCombination k (fun a =>
            aux g hs (d+degree g c.1+degree g c.2.1)
              (fun v => f (c.1 ++ a::v)) c.2.2) (h c.2.1)).sum

def brace (g : A → ℤ) (f : Co k A) (hs : List (Op k A)) : Co k A :=
  aux g hs 0 f

def bracket (g : A → ℤ) (p q : ℤ) (f h : Co k A) : Co k A :=
  brace g f [(q,h)] - koszulSign k (p*q) • brace g h [(p,f)]

/-- Here b₂(sa,sb)=(-1)^(|a|-1)s(ab). -/
def differential (g : A → ℤ) (b : Co k A) (p : ℤ) (f : Co k A) : Co k A :=
  bracket g 1 p b f

/-- Suspended binary brace product. Undo the suspension sign of (f,g)
for the convention in which the unary identity has the original cup. -/
def cup (g : A → ℤ) (b : Co k A) (p q : ℤ) (f h : Co k A) : Co k A :=
  koszulSign k p • brace g b [(p,f),(q,h)]

/-- A label map with a signed rescaling. The two uses below are the
identity with the q-exponent sign, and doubling of the Laurent exponent. -/
def push (φ : A → B) (e : A → ℤ) : Letters k A →ₗ[k] Letters k B :=
  Finsupp.linearCombination k (fun a => Finsupp.single (φ a) (koszulSign k (e a)))

theorem push_single (φ : A → B) (e : A → ℤ) (a : A) (c : k) :
    push φ e (Finsupp.single a c) = Finsupp.single (φ a) (c*koszulSign k (e a)) := by
  rw [push,Finsupp.linearCombination_single,Finsupp.smul_single,smul_eq_mul]

def rel (φ : A → B) (e : A → ℤ) (s : ℤ) (f : Co k A) (F : Co k B) :=
  ∀ w, push φ e (f w) = koszulSign k (s+degree e w) • F (w.map φ)

def opRel (φ : A → B) (e : A → ℤ) (f : Op k A) (F : Op k B) :=
  f.1 = F.1 ∧ rel φ e 0 f.2 F.2

variable {φ : A → B} {e g : A → ℤ} {g' : B → ℤ} {s : ℤ}
  {f h b : Co k A} {F H D : Co k B}

theorem rel.sub (hf : rel φ e s f F) (hh : rel φ e s h H) :
    rel φ e s (f-h) (F-H) := by
  intro w
  rw [Pi.sub_apply,Pi.sub_apply,map_sub,hf w,hh w,smul_sub]

theorem rel.smul (hf : rel φ e s f F) (c : k) : rel φ e s (c • f) (c • F) := by
  intro w
  rw [Pi.smul_apply,Pi.smul_apply,map_smul,hf w,smul_comm]

theorem rel.slot (hf : rel φ e s f F) (l : List A) (a : A) :
    rel φ e (s+degree e l+e a) (fun v => f (l ++ a::v))
      (fun v => F (l.map φ ++ (φ a)::v)) := by
  intro v
  have h : degree e (a::v) = e a + degree e v := by simp [degree]
  rw [hf (l ++ a::v),degree_append,h,List.map_append,List.map_cons,add_assoc,add_assoc]

theorem linear_rule {a : ℤ} {u : A → Letters k A} {v : B → Letters k B}
    (h : ∀ x, push φ e (u x) = koszulSign k (a+e x) • v (φ x))
    (z : Letters k A) : push φ e (Finsupp.linearCombination k u z) =
      koszulSign k a • Finsupp.linearCombination k v (push φ e z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add,smul_add]
  | single x c =>
    rw [Finsupp.linearCombination_single,map_smul,h x,push_single,Finsupp.linearCombination_single,
      koszulSign_add,mul_smul,mul_smul,smul_comm c (koszulSign k a)]

theorem scalar_sum {J : Type*} (c : k) (L : List J) (f : J → Letters k B) :
    c • (L.map f).sum = (L.map fun j => c • f j).sum := by
  induction L with
  | nil => simp
  | cons x L ih => rw [List.map_cons,List.sum_cons,smul_add,ih,List.map_cons,List.sum_cons]

theorem rel.auxiliary (hf : rel φ e s f F) (hg : ∀ x, g' (φ x) = g x)
    {hs : List (Op k A)} {Hs : List (Op k B)} (hh : List.Forall₂ (opRel φ e) hs Hs)
    (d : ℤ) : rel φ e s (aux g hs d f) (aux g' Hs d F) := by
  have de (l : List A) : degree g' (l.map φ) = degree g l := by
    simp only [degree,List.map_map,Function.comp_def,hg]
  induction hh generalizing s f F d with
  | nil => exact hf
  | @cons x y xs ys he _ ih =>
    obtain ⟨q,h₀⟩ := x
    obtain ⟨q',H₀⟩ := y
    obtain ⟨eq,h₁⟩ := he
    change q = q' at eq
    subst q'
    change rel φ e 0 h₀ H₀ at h₁
    intro w
    simp only [aux]
    rw [cuts_map,map_list_sum,List.map_map,List.map_map,scalar_sum]
    apply congrArg List.sum
    apply List.map_congr_left
    rintro ⟨l,m,r⟩ hcut
    have t (a : A) :=
      ih (hf.slot l a) (d+degree g l+degree g m) r
    have degree_eq : s+degree e w = s+degree e l+degree e r+degree e m := by
      rw [← cuts_eq hcut,degree_append,degree_append]; omega
    simp only [Function.comp_apply,de,map_smul]
    have step := linear_rule (φ:=φ) (e:=e) (a:=s+degree e l+degree e r)
      (u:=fun a => aux g xs (d+degree g l+degree g m) (fun v => f (l++a::v)) r)
      (v:=fun a => aux g' ys (d+degree g l+degree g m)
        (fun v => F (l.map φ++a::v)) (r.map φ))
      (fun a => by rw [show s+degree e l+degree e r+e a =
        s+degree e l+e a+degree e r by omega]; exact t a) (h₀ m)
    rw [step,h₁ m,zero_add,map_smul,← mul_smul (koszulSign k (s+degree e l+degree e r))
      (koszulSign k (degree e m)),← koszulSign_add,degree_eq,smul_comm]

theorem rel.braces (hf : rel φ e 0 f F) (hg : ∀ x, g' (φ x) = g x)
    {hs : List (Op k A)} {Hs : List (Op k B)} (hh : List.Forall₂ (opRel φ e) hs Hs) :
    rel φ e 0 (brace g f hs) (brace g' F Hs) := hf.auxiliary hg hh 0

theorem rel.brackets (hf : rel φ e 0 f F) (hh : rel φ e 0 h H)
    (hg : ∀ x, g' (φ x) = g x) (p q : ℤ) :
    rel φ e 0 (bracket g p q f h) (bracket g' p q F H) :=
  (hf.braces hg (.cons ⟨rfl,hh⟩ .nil)).sub
    ((hh.braces hg (.cons ⟨rfl,hf⟩ .nil)).smul _)

theorem rel.differentials (hf : rel φ e 0 f F) (hb : rel φ e 0 b D)
    (hg : ∀ x, g' (φ x) = g x) (p : ℤ) :
    rel φ e 0 (differential g b p f) (differential g' D p F) :=
  hb.brackets hf hg 1 p

theorem rel.cups (hf : rel φ e 0 f F) (hh : rel φ e 0 h H) (hb : rel φ e 0 b D)
    (hg : ∀ x, g' (φ x) = g x) (p q : ℤ) :
    rel φ e 0 (cup g b p q f h) (cup g' D p q F H) :=
  (hb.braces hg (.cons ⟨rfl,hf⟩ (.cons ⟨rfl,hh⟩ .nil))).smul _

#print axioms rel.braces
#print axioms rel.brackets
#print axioms rel.differentials
#print axioms rel.cups
end HigherReconstruction.OddRoof.Taylor
