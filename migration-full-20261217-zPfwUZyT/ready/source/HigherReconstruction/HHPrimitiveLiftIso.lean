import HigherReconstruction.HHPrimitiveRestrict

/-!
# §4: the new-stage bar isomorphism

On layers r>q use the *specified* lower inverse. On r=q use the
corrected top coefficient of the forward lift. Below q both retained
alphabets have zero layer. Invert the forward Taylor map itself to
obtain a genuine inverse, rather than asserting that an independently
constructed reverse lift already is that inverse.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k R A B X : Type u} [Field k] [Ring R] [Algebra k R] [AddCommGroup X] [Module k X]
  {q p : ℤ} {M : Model k A R} {N : Model k B R} {D : Actions k R X}


variable {a : A → ℤ} {b : B → ℤ} {f : Arrays k A B} {g : Arrays k B A}

theorem lower_letter (gr : Graded a b f) {r : ℤ} (hr : q < r) (x : Top k a r) :
    zeroLift b q f (letter (out k a r x)) =
      letter (out k b r (topUnary r gr x)) := by
  rw [← lower_project,LinearMap.comp_apply,expand_letter]
  change diagonal (letterCut b (q+1)) (letter (out k b r (topUnary r gr x))) = _
  rw [diagonal_letter,letterCut_fixed _ _ _ (fun j hj => by
    have d : b j = r := out_weight (topUnary r gr x) hj
    omega)]

theorem lower_unary (gf : Graded a b f) (gg : Graded b a g)
    (inv : (zeroLift a q g).comp (zeroLift b q f) = stage a (q+1))
    {r : ℤ} (hr : q < r) : Function.LeftInverse (topUnary r gg) (topUnary r gf) := by
  intro x
  apply Subtype.ext
  apply read_letter_eq
  have e := LinearMap.congr_fun inv (letter (out k a r x))
  rw [LinearMap.comp_apply,lower_letter gf hr,lower_letter gg hr] at e
  change _ = diagonal (letterCut a (q+1)) (letter (out k a r x)) at e
  rw [diagonal_letter,letterCut_fixed _ _ _ (fun j hj => by
    have d : a j = r := out_weight x hj
    omega)] at e
  exact e

theorem missing_layer {r : ℤ} (low : ∀ x, r < a x) (y : Top k a r) : y = 0 := by
  apply Subtype.ext
  apply Finsupp.ext
  intro x
  change y.val x = 0
  by_contra nz
  have h : a x = r := out_weight y (Finsupp.mem_support_iff.mpr nz)
  exact (low x).ne h.symm

theorem unary_on_window (gf : Graded a b f) (gg : Graded b a g)
    (inv : (zeroLift a q g).comp (zeroLift b q f) = stage a (q+1))
    (inv' : (zeroLift b q f).comp (zeroLift a q g) = stage b (q+1))
    (bot : ∀ x, q ≤ a x) (bot' : ∀ y, q ≤ b y)
    (top : Function.Bijective (topUnary q gf)) : Function.Bijective (unary f) := by
  apply unary_bijective gf
  intro r
  rcases lt_trichotomy r q with hr | hr | hr
  · refine ⟨fun x y _ => ?_,fun y => ⟨0,?_⟩⟩
    · exact (missing_layer (fun x => hr.trans_le (bot x)) x).trans
        (missing_layer (fun x => hr.trans_le (bot x)) y).symm
    · rw [map_zero,missing_layer (fun x => hr.trans_le (bot' x)) y]
  · exact hr.symm ▸ top
  · exact ⟨(lower_unary gf gg inv hr).injective,(lower_unary gg gf inv' hr).surjective⟩

namespace Cut

variable (m : ∀ a, M.m [a] = 0) (n : ∀ b, N.m [b] = 0) (h : q ≤ -1)
  (l : LowerArrow M N q) (r : LowerArrow N M q)

theorem up_top_bijective (M : Model k A R) (m : ∀ a, M.m [a] = 0) :
    Function.Bijective (topUnary q (window M m h).gr) := by
  let w := window M m h
  refine ⟨up_top_inj M m h,fun x => ⟨topUnary q w.proj.grade x,?_⟩⟩
  apply Subtype.ext
  apply read_letter_eq
  change letter (unary w.j (unary w.proj.f (out k M.g q x))) = letter (out k M.g q x)
  rw [← expand_letter,← expand_letter,← LinearMap.comp_apply,w.jp]
  change diagonal (letterCut M.g q) (letter (out k M.g q x)) = _
  rw [diagonal_letter,letterCut_fixed _ _ _ (fun _ ha => (out_weight x ha).ge)]

theorem stage_top (deep : q ≤ -2) (e : l.f [] = 0) (F : Lift l h)
    (top : Function.Bijective (topUnary q F.property.grade)) :
    Function.Bijective (topUnary q (asStage m n h l deep e F).grade) := by
  have eq : (topUnary q (asStage m n h l deep e F).grade :
      Top k (grade M.g q) q → Top k (grade N.g q) q) =
        (topUnary q F.property.grade) ∘ (topUnary q (window M m h).gr) := by
    funext x
    apply Subtype.ext
    apply read_letter_eq
    change letter (unary (pre M.g q F.val) (out k (grade M.g q) q x)) =
      letter (unary F.val (unary (up k M.g q) (out k (grade M.g q) q x)))
    rw [← expand_letter,← expand_letter,← expand_letter,expand_pre,LinearMap.comp_apply]
  rw [eq]
  exact top.comp (up_top_bijective h M m)

theorem stage_iso (deep : q ≤ -2) (e : l.f [] = 0) (e' : r.f [] = 0)
    (inv : l.Retracts r) (inv' : r.Retracts l) (F : Lift l h) (G : Lift r h)
    (top : Function.Bijective (topUnary q F.property.grade)) :
    ∃ t : Transition (model N n h) (model M m h), t.f [] = 0 ∧
      (expand t.f).comp (expand (asStage m n h l deep e F).f) = LinearMap.id ∧
      (expand (asStage m n h l deep e F).f).comp (expand t.f) = LinearMap.id := by
  apply Coal.inverse_transition (asStage m n h l deep e F) F.property.empty
  exact unary_on_window (asStage m n h l deep e F).grade (asStage n m h r deep e' G).grade
    (pre_retract h l r inv F G) (pre_retract h r l inv' G F) (bottom M m h) (bottom N n h)
    (stage_top m n h l deep e F top)

#print axioms lower_unary
#print axioms unary_on_window
#print axioms stage_iso
end Cut
end HigherReconstruction.HHPrimitive

