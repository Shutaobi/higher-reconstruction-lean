import HigherReconstruction.DiagonalBRTVCWOmegaCupAssocBoundedTriple31
import HigherReconstruction.DiagonalBRTVCWOmegaCupStageRebase31

/-! Reassociate the actual bounded triple in an arbitrary exterior
arity target. The only row casts move along the already specified
integer degree and two length equalities. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open GenericRaw (RowAt)
open BoundedSingularStage (Carrier idx)
open BoundedSingularInternal (move move_refl)
open scoped BigOperators
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C D : BoundedCoh R}

def cupTripleRowRebase31 {q q' : ℤ} {n n' t t' : ℕ}
    (eq : q=q') (en : n=n') (et : t=t') (i : ℤ)
    (f : RowAt k (A.term i) (D.term (idx q n t i)) n t) :
    RowAt k (A.term i) (D.term (idx q' n' t' i)) n' t' :=
  cupRowRebaseBoth31 k q' i en et
    (cast (congrArg (fun d : ℤ => RowAt k (A.term i) (D.term (idx d n t i)) n t) eq) f)

theorem cupTripleRowRebase_apply31 {q q' : ℤ} {n n' t t' : ℕ}
    (eq : q=q') (en : n=n') (et : t=t') (i : ℤ)
    (f : RowAt k (A.term i) (D.term (idx q n t i)) n t) (x : stage k (A.term i) n') :
    cupTripleRowRebase31 k eq en et i f x =
      arityCast31 k (D.term (idx q' n' t' i)) et
        (move k D t ((congrArg (fun d : ℤ => idx d n t i) eq).trans
          (congrArg₂ (fun w z : ℕ => idx q' w z i) en et))
          (f (arityCast31 k (A.term i) en.symm x))) := by
  cases eq
  cases en
  cases et
  calc
    _ = f x := rfl
    _ = _ := by
      simp only [arityCast_self_apply31,move_refl,LinearMap.id_apply]

theorem cupTripleRowRebase_sum31 {q q' : ℤ} {n n' t t' : ℕ}
    (eq : q=q') (en : n=n') (et : t=t') (i : ℤ) {e : ℕ}
    (f : Fin e → RowAt k (A.term i) (D.term (idx q n t i)) n t) :
    cupTripleRowRebase31 k eq en et i (∑ j, f j) =
      ∑ j, cupTripleRowRebase31 k eq en et i (f j) := by
  cases eq
  cases en
  cases et
  rfl

theorem cupTripleRowRebase_arity_after31 {q q' : ℤ} {n n' t t' : ℕ}
    (eq : q=q') (en : n=n') (et : t=t') (i : ℤ)
    (f : RowAt k (A.term i) (D.term (idx q n t i)) n t) :
    cupTripleRowRebase31 k eq (rfl : n'=n') et i (cupRowRebaseBoth31 k q i en (rfl : t=t) f) =
      cupTripleRowRebase31 k eq en et i f := by
  cases en
  rfl

theorem boundedCupTriple_rebase_assoc31 (r s q : ℤ) (p m l n t uₒ v : ℕ) (en : p+(m+l)=n)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) (c : Carrier k C D v q) (i : ℤ) :
    cupTripleRowRebase31 k (add_assoc r s q) ((Nat.add_assoc p m l).trans en)
      (Nat.add_assoc t uₒ v) i (boundedCupTripleLeft31 k r s q p m l t uₒ v a b c i) =
    cupRowRebaseBoth31 k (r+(s+q)) i en (rfl : t+(uₒ+v)=t+(uₒ+v))
      (boundedCupTripleRight31 k r s q p m l t uₒ v a b c i) := by
  cases en
  apply LinearMap.ext
  intro x
  rw [cupTripleRowRebase_apply31]
  exact boundedCupTriple_assoc_apply31 k r s q p m l t uₒ v a b c i x

#print axioms cupTripleRowRebase_apply31
#print axioms cupTripleRowRebase_sum31
#print axioms cupTripleRowRebase_arity_after31
#print axioms boundedCupTriple_rebase_assoc31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
