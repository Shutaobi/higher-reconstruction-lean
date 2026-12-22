import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot

/-! The ordinary algebra underlying the one-object strictly unital
block quotient: one generator per actual nonempty suspended word.
This defines the presented algebra, not its differential or the unit
quasi-isomorphism. The two relations are precisely the unit relations
in COS Lemma 3.9, with the already chosen basis unit. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift

abbrev NonemptyBlock21 (J : ℤ → Type) := {w : List (Sigma J) // w ≠ []}

def unitBlock21 {J : ℤ → Type} (u : Sigma J) : NonemptyBlock21 J :=
  ⟨[u], by simp⟩

abbrev RawBlockAlgebra21 (k : Type) [Field k] (J : ℤ → Type) :=
  FreeAlgebra k (NonemptyBlock21 J)

def bareBlock21 (k : Type) [Field k] {J : ℤ → Type} (b : NonemptyBlock21 J) :
    RawBlockAlgebra21 k J := FreeAlgebra.ι k b

inductive BlockUnitRel21 (k : Type) [Field k] {J : ℤ → Type} (u : Sigma J) :
    RawBlockAlgebra21 k J → RawBlockAlgebra21 k J → Prop
  | unit : BlockUnitRel21 k u (bareBlock21 k (unitBlock21 u)) 1
  | high (b : NonemptyBlock21 J) (_hu : u ∈ b.val) (_hb : 2 ≤ b.val.length) :
      BlockUnitRel21 k u (bareBlock21 k b) 0

abbrev NormalizedBlockAlgebra21 (k : Type) [Field k] {J : ℤ → Type} (u : Sigma J) :=
  RingQuot (BlockUnitRel21 k u)

variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J)

def normalizedBlockMk21 : RawBlockAlgebra21 k J →ₐ[k] NormalizedBlockAlgebra21 k u :=
  RingQuot.mkAlgHom k (BlockUnitRel21 k u)

def normalizedBlock21 (b : NonemptyBlock21 J) : NormalizedBlockAlgebra21 k u :=
  normalizedBlockMk21 u (bareBlock21 k b)

theorem normalizedBlock_unit21 :
    normalizedBlock21 (k:=k) u (unitBlock21 u) = 1 := by
  have e : BlockUnitRel21 k u (bareBlock21 k (unitBlock21 u)) 1 := .unit
  exact (RingQuot.mkAlgHom_rel k e).trans (map_one (normalizedBlockMk21 u))

theorem normalizedBlock_high21 (b : NonemptyBlock21 J) (hu : u ∈ b.val)
    (hb : 2 ≤ b.val.length) : normalizedBlock21 (k:=k) u b = 0 := by
  have e : BlockUnitRel21 k u (bareBlock21 k b) 0 := .high b hu hb
  exact (RingQuot.mkAlgHom_rel k e).trans (map_zero (normalizedBlockMk21 u))

variable {R : Type*} [Semiring R] [Algebra k R]

def normalizedBlockEval21 (v : NonemptyBlock21 J → R)
    (hu : v (unitBlock21 u) = 1)
    (hh : ∀ b : NonemptyBlock21 J, u ∈ b.val → 2 ≤ b.val.length → v b = 0) :
    NormalizedBlockAlgebra21 k u →ₐ[k] R :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k v, by
    intro a b h
    cases h with
    | unit => simpa [bareBlock21] using hu
    | high c hx hn => simpa [bareBlock21] using hh c hx hn⟩

theorem normalizedBlockEval_onBlock21 (v : NonemptyBlock21 J → R)
    (hu : v (unitBlock21 u) = 1)
    (hh : ∀ b : NonemptyBlock21 J, u ∈ b.val → 2 ≤ b.val.length → v b = 0)
    (b : NonemptyBlock21 J) :
    normalizedBlockEval21 (k:=k) u v hu hh (normalizedBlock21 (k:=k) u b) = v b := by
  change normalizedBlockEval21 (k:=k) u v hu hh
    (RingQuot.mkAlgHom k (BlockUnitRel21 k u) (bareBlock21 k b)) = _
  rw [normalizedBlockEval21,RingQuot.liftAlgHom_mkAlgHom_apply]
  exact FreeAlgebra.lift_ι_apply (R:=k) v b

#print axioms normalizedBlock_unit21
#print axioms normalizedBlock_high21
#print axioms normalizedBlockEval21
#print axioms normalizedBlockEval_onBlock21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
