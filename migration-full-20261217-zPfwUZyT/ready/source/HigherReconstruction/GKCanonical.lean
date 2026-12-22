import HigherReconstruction.GKExtended

/-!
# The literal canonical quotient by ΛeΛ
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Edge Vanish
universe u
variable {R : Type u} [CommRing R] {S : Type u} [Ring S] [Algebra R S]
  {b : Weyl.Vec R} {I : Ideal R}
  {B : Type u} [Ring B] [Algebra R B] {D : Diagram b B}



open BalancedModel
namespace Extending


def byVertex (e : B) : Ideal B := (TwoSidedIdeal.span {e}).asIdeal

instance (e : B) : (byVertex e).IsTwoSided := by unfold byVertex;infer_instance

abbrev DeleteAt (e : B) := B ⧸ byVertex e

def out (R : Type u) [CommRing R] [Algebra R B] (e : B) : B →ₐ[R] DeleteAt e :=
  Ideal.Quotient.mkₐ R _

/-- No assumed choice of an algebra quotient. Actual finite-sum kernel
description for the canonical two-sided span quotient. -/
theorem canonical (R : Type u) [CommRing R] [Algebra R B] {e : B} (idem : e * e = e) :
    QuotientBy (out R e) e where
  idem := idem
  kills := Ideal.Quotient.eq_zero_iff_mem.mpr
    (TwoSidedIdeal.subset_span (Set.mem_singleton e))
  onto := Ideal.Quotient.mk_surjective
  sums := by
    intro P zero piece add x hx
    have ix : x ∈ byVertex e := Ideal.Quotient.eq_zero_iff_mem.mp hx
    rw [byVertex,TwoSidedIdeal.mem_asIdeal] at ix
    suffices ∀ a d, P (a * x * d) by simpa only [one_mul,mul_one] using this 1 1
    refine TwoSidedIdeal.span_induction (p:=fun z _ => ∀ a d, P (a*z*d))
      ?_ ?_ ?_ ?_ ?_ ?_ ix
    · rintro y hy
      rw [Set.mem_singleton_iff] at hy
      rw [hy]
      exact piece
    · intro a d;rw [mul_zero,zero_mul];exact zero
    · intro y z _ _ hy hz a d;rw [mul_add,add_mul];exact add _ _ (hy _ _) (hz _ _)
    · intro z _ hz a d;rw [mul_neg,←neg_mul];exact hz _ _
    · intro g z _ hz a d;rw [←mul_assoc];exact hz _ _
    · intro g z _ hz a d;rw [←mul_assoc,mul_assoc _ g d];exact hz _ _

theorem at_none (D : Extended b B) : QuotientBy (out R (D.E none)) (D.E none) :=
  canonical R (by rw [D.ortho,if_pos rfl])

#print axioms canonical
#print axioms at_none

end Extending

end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

