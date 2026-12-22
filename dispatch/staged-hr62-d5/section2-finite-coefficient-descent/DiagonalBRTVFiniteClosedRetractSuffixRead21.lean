import HigherReconstruction.DiagonalBRTVFiniteClosedRetractSuffixEdge21

/-! At a retract node the actual Fold keeps the child roster. Its new
homotopy retains the given h, plus the original signed Fold correction. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Suffix
open DiagonalTower DiagonalWeights DiagonalEnriched DiagonalClasses Line
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {X Y : S} {G : ℤ → S} {m n : ℤ}

theorem foldRetractOfFiniteClosedGradedRetract_read21
    (F : Fold L G Y (m-n)) (r : L.FiniteClosedGradedRetract21 X Y n) (i : F.R.I) :
    (F.retract (m:=m) (edgeOfFiniteClosedGradedRetract21 r)).ex i =
        L.m (show m-n+n=m by omega) (F.ex i) r.inc.val ∧
    (F.retract (m:=m) (edgeOfFiniteClosedGradedRetract21 r)).ep i =
        L.m (show -n + -(m-n) = -m by omega) r.proj.val (F.ep i) ∧
    (F.retract (m:=m) (edgeOfFiniteClosedGradedRetract21 r)).h =
        r.homotopy + twist n
          (L.m (show -n + (-1+n) = -1 by omega) r.proj.val (L.m rfl F.h r.inc.val)) :=
  ⟨rfl,rfl,rfl⟩

#print axioms foldRetractOfFiniteClosedGradedRetract_read21
end HigherReconstruction.PointRecovery.Morita.Table.Suffix
end
