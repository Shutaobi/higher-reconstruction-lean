import HigherReconstruction.ContactLaurentScalar

/-! Literal exterior-coordinate extraction of the scalar equation from
the even/odd Schouten bracket. No Jacobi or formality assertion is
made here: those concern the entire polyvector complex. -/

noncomputable section
namespace HigherReconstruction.ContactFormal.Series
open Finset Finsupp MvPowerSeries

variable {k J : Type*} [Field k] [Fintype J] [DecidableEq J]

abbrev Poly (k J : Type*) [Field k] := Finset (Option J) → La k J

-- The ordering only fixes signs for nonzero exterior degrees.
def cross (order : Option J → Option J → Prop) [DecidableRel order]
    (s t : Finset (Option J)) : ℕ :=
  ∑ i ∈ s, (t.filter (fun j => order j i)).card

def wedge (order : Option J → Option J → Prop) [DecidableRel order]
    (p q : Poly k J) (s : Finset (Option J)) : La k J :=
  ∑ a ∈ s.powerset, (-1 : La k J) ^ (cross order a (s \ a)) * p a * q (s \ a)

def contract (order : Option J → Option J → Prop) [DecidableRel order]
    (i : Option J) (p : Poly k J) (s : Finset (Option J)) : La k J :=
  if i ∈ s then 0 else (-1 : La k J) ^ (s.filter (fun j => order j i)).card * p (insert i s)

def applyCoordinate : Option J → Module.End k (La k J)
  | Option.none => -uEuler
  | Option.some j => dxLaurent j

def schoutenEvenOdd (order : Option J → Option J → Prop) [DecidableRel order]
    (p q : Poly k J) (s : Finset (Option J)) : La k J :=
  ∑ i, (wedge order (fun a => applyCoordinate i (p a)) (contract order i q) s -
    wedge order (fun a => applyCoordinate i (q a)) (contract order i p) s)

omit [Fintype J] in
@[simp] theorem wedge_scalar (order : Option J → Option J → Prop) [DecidableRel order]
    (p q : Poly k J) : wedge order p q ∅ = p ∅ * q ∅ := by
  simp [wedge,cross]

omit [Fintype J] in
@[simp] theorem contract_scalar (order : Option J → Option J → Prop) [DecidableRel order]
    (i : Option J) (p : Poly k J) : contract order i p ∅ = p {i} := by
  simp [contract]

theorem scalar_projection (order : Option J → Option J → Prop) [DecidableRel order]
    (p q : Poly k J) (p0 : ∀ i, p {i} = 0)
    (h b : S (k:=k) (J:=J)) (a : J → S (k:=k) (J:=J))
    (hp : p ∅ = mon 1 h) (ha : ∀ j, q {some j} = mon 0 (a j))
    (hb : q {none} = -(mon 0 b)) :
    schoutenEvenOdd order p q ∅ = mon 1 (vector a h + b*h) := by
  rw [schoutenEvenOdd, Fintype.sum_option]
  simp only [wedge_scalar,contract_scalar,p0,mul_zero,sub_zero, hp,ha,hb,applyCoordinate,
    LinearMap.neg_apply]
  rw [add_comm]
  change (∑ j, dxLaurent j (mon 1 h) * mon 0 (a j)) +
    (-(uEuler (mon 1 h))) * (-(mon 0 b)) = _
  trans (∑ j, dxLaurent j (mon 1 h) * mon 0 (a j)) + uEuler (mon 1 h) * mon 0 b
  · exact congrArg (fun z : La k J => (∑ j, dxLaurent j (mon 1 h) * mon 0 (a j)) + z)
      (neg_mul_neg (uEuler (mon 1 h)) (mon 0 b))
  rw [← scalar_bracket h b a, scalarBracket]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  · exact mul_comm _ _

#print axioms scalar_projection
end HigherReconstruction.ContactFormal.Series
