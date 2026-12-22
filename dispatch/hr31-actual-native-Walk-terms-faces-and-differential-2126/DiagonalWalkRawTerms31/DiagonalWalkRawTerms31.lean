import HigherReconstruction.DiagonalWalkCoeffs

/-! The full coefficient product on each actual dg-category Table. This is
the product over all words, not a direct sum or a bounded arity complex.
Its multilinear submodule uses precisely the existing Walk.Slot condition. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {r p n : ℤ} {x y z d : S}
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 95000

/-- Evaluating at the native degree removes the irrelevant equality witness
from the product index. The old TermsAt convention is recovered by transport. -/
abbrev RawTerms31 (L : Table.{u,v,w} k S) (r : ℤ) :=
  ∀ (x y : S) (a : Walk L x y), (L.hom x y).X (a.deg+r)

def rawCoeff31 (f : RawTerms31 L r) : TermsAt L r :=
  fun {_ _ _} a h => h ▸ f _ _ a

def rawOfTerms31 (f : TermsAt L r) : RawTerms31 L r :=
  fun _ _ a => f a rfl

theorem rawOfTerms_rawCoeff31 (f : RawTerms31 L r) : rawOfTerms31 (rawCoeff31 f) = f := rfl

theorem rawCoeff_rawOfTerms31 (f : TermsAt L r) :
    @Eq (TermsAt L r) (@rawCoeff31 k _ S L r (rawOfTerms31 f)) (@f) := by
  funext x y n a h
  subst n
  rfl

def rawCoeffEval31 (a : Walk L x y) (h : a.deg+r=n) :
    RawTerms31 L r →ₗ[k] (L.hom x y).X n where
  toFun f := rawCoeff31 f a h
  map_add' f g := by subst n; rfl
  map_smul' c f := by subst n; rfl

def rawSlotEval31 (v : Walk L y z) (u : Walk L x d)
    (h : v.deg+(p-1+u.deg)+r=n) (a : (L.hom d y).X p) :
    RawTerms31 L r →ₗ[k] (L.hom x z).X n :=
  rawCoeffEval31 (v.append (.cons a u)) (by rw [deg_append,deg_cons]; exact h)

theorem rawSlotEval31_apply (v : Walk L y z) (u : Walk L x d)
    (h : v.deg+(p-1+u.deg)+r=n) (a : (L.hom d y).X p) (f : RawTerms31 L r) :
    rawSlotEval31 v u h a f = Slot (rawCoeff31 f) v u h a := rfl

def multilinearTerms31 (L : Table.{u,v,w} k S) (r : ℤ) : Submodule k (RawTerms31 L r) where
  carrier := {f | Multilinear (rawCoeff31 f)}
  zero_mem' := by
    intro x y z d p n v u h
    refine ⟨0, fun a => ?_⟩
    change rawSlotEval31 v u h a 0 = 0
    exact map_zero _
  add_mem' := by
    intro f g hf hg
    change Multilinear (rawCoeff31 f) at hf
    change Multilinear (rawCoeff31 g) at hg
    intro x y z d p n v u h
    obtain ⟨F,hF⟩ := hf (p:=p) (n:=n) v u h
    obtain ⟨G,hG⟩ := hg (p:=p) (n:=n) v u h
    refine ⟨F+G, fun a => ?_⟩
    change rawSlotEval31 v u h a (f+g) = F a + G a
    rw [map_add, rawSlotEval31_apply, rawSlotEval31_apply, hF a, hG a]
  smul_mem' := by
    intro c f hf
    change Multilinear (rawCoeff31 f) at hf
    intro x y z d p n v u h
    obtain ⟨F,hF⟩ := hf (p:=p) (n:=n) v u h
    refine ⟨c • F, fun a => ?_⟩
    change rawSlotEval31 v u h a (c • f) = c • F a
    rw [map_smul, rawSlotEval31_apply, hF a]

theorem mem_multilinearTerms31 (f : RawTerms31 L r) :
    f ∈ multilinearTerms31 L r ↔ Multilinear (rawCoeff31 f) := Iff.rfl

#print axioms rawOfTerms_rawCoeff31
#print axioms rawCoeff_rawOfTerms31
#print axioms rawCoeffEval31
#print axioms rawSlotEval31_apply
#print axioms multilinearTerms31
#print axioms mem_multilinearTerms31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
