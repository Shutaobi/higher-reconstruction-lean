import HigherReconstruction.DiagonalActionEvaluation

/-! # A cocycle representing an endomorphism acts on an exact lifted vector -/
namespace HigherReconstruction.DiagonalAction
noncomputable section
open DiagonalRight DiagonalTower DiagonalEnriched DiagonalClasses DiagonalWeights
universe u v w
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
    {M N P : ModuleR Q} {X : Q.Obj} {n : ℤ}

theorem act_via (R : Resolution N) (i : Natural M N)
    (y : cycles (M.c X) 0) (x : cycles (maps M M) n)
    (z : H (maps R.J R.J) n) (t : cycles (maps M R.J) n)
    (e : onH (before (R.unit.comp i) R.J) n z = cls (maps M R.J) n t)
    (h : t.val = times (zero_add n) (closedMap (R.unit.comp i)) x.val) :
    act R (X := X) (onCycles (i.atObj X) 0 y) n z =
      cls (N.c X) n (onCycles (i.atObj X) n (onCycles (test M (M := M) (X := X) y) n x)) := by
  apply (onH_bij (R.unit.atObj X) (R.iso X) n).1
  rw [act_spec,act_pre R i y,e,act_post (R.unit.comp i) y x t h,onH_cls,onH_cls,onH_cls]
  rfl

#print axioms act_via
end
end HigherReconstruction.DiagonalAction
