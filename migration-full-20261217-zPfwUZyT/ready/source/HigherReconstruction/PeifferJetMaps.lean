import HigherReconstruction.PeifferJetBound

/-! # Contact group homomorphisms and transporter cosets -/
noncomputable section
namespace HigherReconstruction.ContactDescent
universe u v w z
variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
set_option maxHeartbeats 950000
set_option maxRecDepth 3200

open ContactFormal.Adic
variable (I : Ideal A) [I.IsPrime] {m n r : ℕ}

@[ext] theorem group_ext {g h : group k A} (H : ∀ x, g.val x = h.val x) : g = h :=
  Subtype.ext (LinearEquiv.ext H)

theorem mul_apply (g h : group k A) (x : A) : (g*h).val x = g.val (h.val x) := rfl

theorem inv_apply (g : group k A) (x : A) : (g⁻¹).val x = g.val.symm x := rfl

def restrict (h : m ≤ n) : group k (Quot I n) →* group k (Quot I m) where
  toFun g := Element.descend (drop (k:=k) I h) (drop_surjective I h) g
    ⟨preserves_weight I h g,preserves_weight I h g⁻¹⟩
  map_one' := by
    apply group_ext
    intro x
    obtain ⟨x,rfl⟩ := drop_surjective (k:=k) I h x
    rw [Element.descend_apply]
    rfl
  map_mul' g t := by
    apply group_ext
    intro x
    obtain ⟨x,rfl⟩ := drop_surjective (k:=k) I h x
    rw [mul_apply,Element.descend_apply,Element.descend_apply,Element.descend_apply]
    rfl

@[simp] theorem restrict_apply (h : m ≤ n) (g : group k (Quot I n)) (x : Quot I n) :
    (restrict I h g).val (drop (k:=k) I h x) = drop (k:=k) I h (g.val x) :=
  Element.descend_apply _ (drop_surjective I h) g ⟨preserves_weight I h g,preserves_weight I h g⁻¹⟩ x

theorem restrict_comp (h : m ≤ n) (t : n ≤ r) (g : group k (Quot I r)) :
    restrict I h (restrict I t g) = restrict I (h.trans t) g := by
  apply group_ext
  intro x
  obtain ⟨x,rfl⟩ := drop_surjective (k:=k) I (h.trans t) x
  rw [← drop_comp I h t,restrict_apply,restrict_apply,drop_comp,drop_comp,restrict_apply]

def stabilizer (k : Type u) [Field k] [Algebra k A] (x : A) : Subgroup (group k A) where
  carrier := {g | g.val x = x}
  one_mem' := rfl
  mul_mem' := by
    intro g t h l
    change g.val (t.val x) = x
    exact (congrArg g.val l).trans h
  inv_mem' := by
    intro g h
    exact (congrArg g.val.symm (Eq.symm h)).trans (g.val.symm_apply_apply x)

variable (k)
def Transport (I : Ideal A) (F G : A) (n : ℕ) : Set (group k (Quot I n)) :=
  {g | g.val (cut (k:=k) I n F) = cut (k:=k) I n G}

variable {k}
variable (F G : A)

def lower (n m : ℕ) (h : m ≤ n) (p : Transport k I F G n) :
    Transport k I F G m := by
  refine ⟨restrict I h p.val,?_⟩
  change (restrict I h p.val).val (cut (k:=k) I m F) = cut (k:=k) I m G
  rw [← drop_cut (k:=k) I h F,restrict_apply,p.property,drop_cut]

theorem lower_comp (r n m : ℕ) (t : n ≤ r) (h : m ≤ n) (p : Transport k I F G r) :
    lower I F G n m h (lower I F G r n t p) = lower I F G r m (h.trans t) p :=
  Subtype.ext (restrict_comp I h t p.val)

theorem lower_range (h : m ≤ n) (a : Transport k I F G n) :
    Set.range (lower (k:=k) I F G n m h) =
    Subtype.val ⁻¹' ((fun x => restrict I h a.val * x) ''
      (((stabilizer k (cut (k:=k) I n F)).map (restrict I h)) : Set (group k (Quot I m)))) := by
  ext b
  constructor
  · rintro ⟨c,rfl⟩
    refine ⟨_,⟨a.val⁻¹*c.val,?_,rfl⟩,?_⟩
    · change a.val.val.symm (c.val.val (cut (k:=k) I n F)) = cut (k:=k) I n F
      rw [c.property]
      exact (congrArg a.val.val.symm (Eq.symm a.property)).trans (a.val.val.symm_apply_apply _)
    · change restrict I h a.val * restrict I h (a.val⁻¹*c.val) = restrict I h c.val
      rw [← map_mul,mul_inv_cancel_left]
  · rintro ⟨_,⟨t,ht,rfl⟩,e⟩
    have eq : t.val (cut (k:=k) I n F) = cut (k:=k) I n F := ht
    refine ⟨⟨a.val*t,?_⟩,Subtype.ext ?_⟩
    · change a.val.val (t.val (cut (k:=k) I n F)) = cut (k:=k) I n G
      rw [eq,a.property]
    · change restrict I h (a.val*t) = b.val
      exact (map_mul _ _ _).trans e

#print axioms lower_range
end HigherReconstruction.ContactDescent

