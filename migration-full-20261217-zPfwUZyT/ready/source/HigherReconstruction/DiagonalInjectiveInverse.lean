import HigherReconstruction.DiagonalEnrichedBoundaries

/-!
# A quasi-isomorphism between K-injective modules has an explicit homotopy inverse

Both homotopies are boundaries in the complex of genuinely right-linear
maps, not mere homotopies after forgetting the actions.
-/
namespace HigherReconstruction.DiagonalEnriched
noncomputable section
open DiagonalRight DiagonalTower DiagonalWeights
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
    {M N P J : ModuleR Q} {n q t : ℤ}


def postLinear (M : ModuleR Q) (i : Natural N P) : Chain (maps M N) (maps M P) where
  app n := {
    toFun f := times (zero_add n) (closedMap i) f
    map_add' f g := times_add _ _ _ _
    map_smul' c f := by
      apply graded_ext
      intro X q s e x
      exact map_smul ((closedMap i).val X (n+q) s ⟨by omega⟩) c _ }
  comm n f := by
    change (maps M P).d n (times (zero_add n) (closedMap i) f) =
        times (zero_add (n+1)) (closedMap i) ((maps M N).d n f)
    rw [times_d,closed_d,zero_times,zero_add]
    exact if_pos rfl

theorem postLinear_eq (i : Natural N P) (x : (maps M N).X n) :
    (postLinear M i).app n x = times (zero_add n) (closedMap i) x := rfl

theorem inverse_via (i : Natural N P) (hi : i.QuasiIso)
    (hn : KInjective N) (hp : KInjective P) :
    ∃ g : (maps P N).X 0, (maps P N).d 0 g = 0 ∧
      one N - times (add_zero 0) g (closedMap i) ∈ boundaries (maps N N) 0 ∧
      one P - times (zero_add 0) (closedMap i) g ∈ boundaries (maps P P) 0 := by
  obtain ⟨g,hg,e⟩ := boundary_lift (before i N) (hn _ _ i hi) (one N) (closed_d _)
  rw [before_eq] at e
  refine ⟨g,hg,e,?_⟩
  apply boundary_detect (before i P) (hp _ _ i hi)
  · rw [map_sub,show (maps P P).d 0 (one P) = 0 from closed_d _,
      times_closed _ (closed_d _) hg,sub_zero]
  · have h := times_boundary (zero_add 0) (closed_d i) e
    rw [times_sub,times_one] at h
    rw [before_eq,sub_times,one_times,times_assoc _ _ (add_zero 0) (zero_add 0)]
    exact h

#print axioms inverse_via
end
end HigherReconstruction.DiagonalEnriched
