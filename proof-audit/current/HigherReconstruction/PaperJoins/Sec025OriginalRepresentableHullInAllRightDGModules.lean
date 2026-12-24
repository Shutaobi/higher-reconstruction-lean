import HigherReconstruction.DiagonalBRTVNativeSingletonRightConeMatch31
import HigherReconstruction.DiagonalBRTVNativeSizedRightSingletonYoneda31
import HigherReconstruction.DiagonalBRTVHull

/-! Actual right-module consequence of the paper's internal split hull.
The test class lives on ALL genuine right dg modules on L; its cone is
the unlocalized module mapping cone, not a Hull operation on L's labels.
No functor into a triangulated category, no object/cone comparison, and
no individually chosen mark or quasi-inverse are supplied by the caller. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalRight NativeSizedDGRight31
universe u
variable {k : Type u} [Field k] {S : Type (u+1)} {L : Table.{u,u+1,u+1} k S}

/-- The representable of every original hull object belongs to every
graded-summand and actual cone closed class of right modules containing
the original representable generator.  The cone case uses the actual
comparison of the SAME test, not a newly assumed comparison in D(L). -/
theorem originalHullAllActualRepresentablesInThickRightClass25 {K X : S}
    (hx : L.Hull K X) (P : ModuleR (singletonRightSource31 L) → Prop)
    (hK : P (singletonRightRep31 L K))
    (hSplit : ∀ {A B : ModuleR (singletonRightSource31 L)} {j : ℤ},
      (sizedRightAllTable31 (singletonRightSource31 L)).GrSplit A B j → P B → P A)
    (hCone : ∀ {A B : ModuleR (singletonRightSource31 L)} (f : Natural A B),
      P A → P B → P (coneOf f)) : P (singletonRightRep31 L X) := by
  induction hx with
  | base => exact hK
  | @summand X Y n e _ ih =>
    exact hSplit (((sizedRightSingletonYoneda31 L).arrow.graded X Y n).mp e) ih
  | @cone X Y Z e _ _ hx hy =>
    obtain ⟨c,hc⟩ := e
    obtain ⟨m,_⟩ := c.singletonRightCone_match31 hc
    apply hSplit (j:=0) (B:=singletonRightCone31 c.f)
    · exact ⟨degreeZero m.g,degreeZero m.f,m.fg⟩
    · exact hCone (singletonRightPost31 c.f) hx hy

#print axioms originalHullAllActualRepresentablesInThickRightClass25
end HigherReconstruction.PointRecovery.Morita.Table
end
