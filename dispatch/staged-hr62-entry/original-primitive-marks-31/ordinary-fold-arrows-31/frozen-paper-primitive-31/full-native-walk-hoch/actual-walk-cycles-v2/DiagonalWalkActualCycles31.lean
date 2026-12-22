import HigherReconstruction.DiagonalWalkActualHochschild31
import HigherReconstruction.DiagonalWalkDegree

/-! The cycles of the genuine multilinear cochain complex are exactly
the original Walk.Cycle, with the same literal terms at every degree. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalClasses DiagonalTower DiagonalEnriched
universe u v w
variable {k : Type u} [Field k] {S : Type w}
variable {L : Table.{u,max u v,w} k S}
variable {r p n : ℤ} {x y : S}
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 130000

theorem rawOfTerms_eval31 (f : TermsAt L r) (a : Walk L x y) (h : a.deg+r=n) :
    rawCoeff31 (rawOfTerms31 f) a h = f a h := by
  subst n
  rfl

theorem rawOfTerms_multilinear31 (f : TermsAt L r) (hf : Multilinear f) :
    rawOfTerms31 f ∈ multilinearTerms31 L r := by
  change Multilinear (rawCoeff31 (rawOfTerms31 f))
  intro x y z d p n v u h
  obtain ⟨M,hM⟩ := hf (p:=p) (n:=n) v u h
  exact ⟨M,fun a => (rawOfTerms_eval31 f (v.append (.cons a u))
    (by rw [deg_append,deg_cons]; exact h)).trans (hM a)⟩

def actualWalkTerm31 (f : TermsAt L r) (hf : Multilinear f) :
    multilinearTerms31 L r := ⟨rawOfTerms31 f,rawOfTerms_multilinear31 f hf⟩

theorem actualWalkTerm31_eval (f : TermsAt L r) (hf : Multilinear f)
    (a : Walk L x y) (h : a.deg+r=n) :
    rawCoeff31 (actualWalkTerm31 f hf).val a h = f a h := rawOfTerms_eval31 f a h

def actualWalkCycle31 (c : Walk.Cycle L r) : cycles (actualWalkHochschild31 L) r :=
  ⟨actualWalkTerm31 c.terms c.linear, by
    change multilinearDiff31 L r (actualWalkTerm31 c.terms c.linear) = 0
    apply (multilinearDiff31_eq_zero_iff _).mpr
    intro x y n a h
    have E : @Eq (TermsAt L r) (@rawCoeff31 k _ S L r (actualWalkTerm31 c.terms c.linear).val)
        (@c.terms) := rawCoeff_rawOfTerms31 c.terms
    exact (congrArg ((L.hom x y).d n) (actualWalkTerm31_eval c.terms c.linear a h)).trans
      ((c.cycle a h).trans (congrArg
        (fun f : TermsAt L r => rhs f a (congrArg (·+1) h)) E).symm)⟩

def walkCycleOfActual31 (c : cycles (actualWalkHochschild31 L) r) : Walk.Cycle L r where
  terms := rawCoeff31 c.val.val
  linear := c.val.property
  cycle := (multilinearDiff31_eq_zero_iff c.val).mp c.property

def actualWalkCycleEquiv31 (L : Table.{u,max u v,w} k S) (r : ℤ) :
    Walk.Cycle L r ≃ cycles (actualWalkHochschild31 L) r where
  toFun := actualWalkCycle31
  invFun := walkCycleOfActual31
  left_inv c := by
    have e : @(walkCycleOfActual31 (actualWalkCycle31 c)).terms = @c.terms :=
      rawCoeff_rawOfTerms31 c.terms
    have ext {c d : Walk.Cycle L r} (h : @c.terms = @d.terms) : c=d := by
      cases c
      cases d
      congr
    exact ext e
  right_inv c := by
    apply Subtype.ext
    apply Subtype.ext
    exact rawOfTerms_rawCoeff31 c.val.val

def actualWalkClass31 (c : Walk.Cycle L r) : H (actualWalkHochschild31 L) r :=
  cls (actualWalkHochschild31 L) r (actualWalkCycle31 c)

theorem actualWalkClass31_surjective :
    Function.Surjective (actualWalkClass31 (L:=L) (r:=r)) := by
  intro x
  obtain ⟨c, hc⟩ := (exacts (actualWalkHochschild31 L) r).mkQ_surjective x
  exact ⟨walkCycleOfActual31 c, (congrArg (cls (actualWalkHochschild31 L) r)
    ((actualWalkCycleEquiv31 L r).right_inv c)).trans hc⟩

#print axioms rawOfTerms_eval31
#print axioms rawOfTerms_multilinear31
#print axioms actualWalkCycle31
#print axioms actualWalkCycleEquiv31
#print axioms actualWalkClass31_surjective
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
