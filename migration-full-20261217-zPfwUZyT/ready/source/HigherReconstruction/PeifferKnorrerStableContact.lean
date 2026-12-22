import HigherReconstruction.PeifferKnorrerSupport

/-! # The introductory formulation is stable contact, not merely ring isomorphism -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart.Equation
open Characteristic.K.HExt.Polar BRTV.Hyperbolic
universe u
variable {k I J R S : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (E : Equation k I R) (F : Equation k J S) (M : Morse k)
set_option maxHeartbeats 3200000
set_option maxRecDepth 6500

omit [CharZero k] in
theorem contact_iterated_chart (n : ℕ) :
    Contact (iterate E.F n) (iterate (E.split M).potential n) :=
  ⟨rebaseIter (E.move M) n,1,isUnit_one,
    (rebaseIter_potential (E.move M) E.F n).trans
      ((congrArg (fun t => iterate t n) (E.moved M)).trans (one_mul _).symm)⟩

theorem original_stable_contact (roots : HHPrimitive.Block.RootCondition k)
    (odd : (E.split M).o.isSome = (F.split M).o.isSome) (c : E.ResidualContact F M) :
    (E.padLeft F M = 0 ∨ E.padRight F M = 0) ∧
      Contact (iterate E.F (E.padLeft F M)) (iterate F.F (E.padRight F M)) := by
  let a := E.split M
  let b := F.split M
  let m := E.padLeft F M
  let n := E.padRight F M
  change (m = 0 ∨ n = 0) ∧ Contact (iterate E.F m) (iterate F.F n)
  have z : m = 0 ∨ n = 0 := by dsimp [m,n,padLeft,padRight]; omega
  have p : Fintype.card (Split.Pairs (E.pairIndex M) m) =
      Fintype.card (Split.Pairs (F.pairIndex M) n) := by
    rw [Split.pairs_card,Split.pairs_card]
    have aux (j l : ℕ) : j + (l-j) = l + (j-l) := by omega
    exact aux (Fintype.card (E.pairIndex M)) (Fintype.card (F.pairIndex M))
  have c₀ : Contact a.h b.h := a.residual_contact.trans (c.trans b.residual_contact.symm)
  have h := (a.iterate_h m).symm.trans (c₀.trans (b.iterate_h n))
  have t := (a.iterate m).extend_contact (b.iterate n) roots
    ((a.iterate_o m).trans (odd.trans (b.iterate_o n).symm)) h p
  rw [a.iterate_potential,b.iterate_potential] at t
  exact ⟨z,(E.contact_iterated_chart M m).trans (t.trans (F.contact_iterated_chart M n).symm)⟩

#print axioms contact_iterated_chart
#print axioms original_stable_contact
end HigherReconstruction.ResidueDual.Node.Chart.Equation

