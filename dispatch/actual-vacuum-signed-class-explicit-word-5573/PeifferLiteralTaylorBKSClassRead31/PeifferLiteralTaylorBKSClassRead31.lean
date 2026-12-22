import HigherReconstruction.PeifferLiteralNativeTaylorGammaVacuumSign

/-! The original closed word determines the actual value of its class.
Negate that very word, then use the same coefficient chart. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked

open HHPrimitive HHBarMap HHBarMap.DGSide PeifferLinear PeifferBridge TwoTerm
open FiniteQuotient FiniteQuotient.Standard ResidueDual ResidueDual.Series
universe u
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]
  {P : Pack k W.words.fragment.H0} (p : Represents W P)

def literal_vacuum_value31 (q : W.piece 1) (hq : W.d q.val = 0) :
    Omega k P.R :=
  p.e (Periodic.cls (full W) (-1) (D5Contact.Formal.Geometry.BarRead.word W (actualVacuumCycle W q hq)))

omit [Nontrivial W.words.fragment.H0] in
private theorem literal_vacuum_value_congr31
    (q r : W.piece 1) (hq : W.d q.val = 0) (hr : W.d r.val = 0)
    (h : q.val = r.val) :
    literal_vacuum_value31 W p q hq = literal_vacuum_value31 W p r hr := by
  have e : q = r := Subtype.ext h
  subst r
  rfl

theorem literal_vacuum_value_of_bks31
    (t : (balanced W).Choice) (x y z : W.words.fragment.H0)
    (v : W.Q) (r : W.piece 1) (hr : W.d r.val = 0)
    (hs : r.val = -v) (h : ActualVacuumCoefficientClaim W p t x y z v) :
    literal_vacuum_value31 W p r hr = (TwoTerm.minimal (p.coefficient t) t).val x y z := by
  obtain ⟨q,hq,hv,hc⟩ := h
  have hn : W.d (-q).val = 0 := by
    change W.d (-q.val) = 0
    rw [map_neg,hq,neg_zero]
  calc
    _ = literal_vacuum_value31 W p (-q) hn :=
      literal_vacuum_value_congr31 W p r (-q) hr hn (hs.trans (congrArg Neg.neg hv).symm)
    _ = -literal_vacuum_value31 W p q hq := actualVacuumCoefficient_neg W p q hq
    _ = _ := congrArg Neg.neg hc.symm

#print axioms literal_vacuum_value_of_bks31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
end
