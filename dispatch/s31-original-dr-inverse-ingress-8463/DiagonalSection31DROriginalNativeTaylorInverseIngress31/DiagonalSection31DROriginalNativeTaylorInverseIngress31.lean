import HigherReconstruction.DiagonalSection31DROriginalNativeTaylorFlatMap31

/-! The exact all-simplex inverse furnished by Dolgushev--Rogers
for the compatible-window model can be restricted on the original model.
Here only the transport is proved. No inverse or horn filler is assumed
for the original Taylor map, and the named existence on the exact flat
Taylor map is not a consequence of its vertex formula. -/
noncomputable section

namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.DR.Simplicial

private def conjugateHomotopyRead31 {X X' : SetData}
    (E : ∀ n, X.obj n ≃ X'.obj n)
    (hE : ∀ (n m : ℕ) (u : Delta n m) (x : X.obj m),
      X'.pull u (E m x) = E n (X.pull u x))
    {f g : Map X X} {f' g' : Map X' X'}
    (hf : ∀ n x, f'.app n (E n x) = E n (f.app n x))
    (hg : ∀ n x, g'.app n (E n x) = E n (g.app n x))
    (H : Homotopy f' g') : Homotopy f g where
  app n x z := (E n).symm (H.app n (E n x) z)
  natural := by
    intro n m u x z
    apply (E n).injective
    change E n (X.pull u ((E m).symm (H.app m (E m x) z))) =
      E n ((E n).symm (H.app n (E n (X.pull u x)) (z.comp u)))
    calc
      _ = X'.pull u (H.app m (E m x) z) := by
        rw [← hE n m u, (E m).apply_symm_apply]
      _ = H.app n (X'.pull u (E m x)) (z.comp u) := H.natural u (E m x) z
      _ = _ := by rw [hE n m u x, (E n).apply_symm_apply]
  atZero n x :=
    (congrArg (E n).symm ((H.atZero n (E n x)).trans (hf n x))).trans
      ((E n).symm_apply_apply _)
  atOne n x :=
    (congrArg (E n).symm ((H.atOne n (E n x)).trans (hg n x))).trans
      ((E n).symm_apply_apply _)

/-- Inverses and their two simplicial homotopies descend through a
degreewise natural equivalence strictly conjugating the same arrow. -/
def inverseOfDegreewiseConjugation31 {X Y X' Y' : SetData}
    (E : ∀ n, X.obj n ≃ X'.obj n) (B : ∀ n, Y.obj n ≃ Y'.obj n)
    (hE : ∀ (n m : ℕ) (u : Delta n m) (x : X.obj m),
      X'.pull u (E m x) = E n (X.pull u x))
    (hB : ∀ (n m : ℕ) (u : Delta n m) (y : Y.obj m),
      Y'.pull u (B m y) = B n (Y.pull u y))
    {f : Map X Y} {f' : Map X' Y'}
    (hf : ∀ n x, f'.app n (E n x) = B n (f.app n x))
    (H : Inverse f') : Inverse f := by
  let g : Map Y X :=
    { app := fun n y => (E n).symm (H.g.app n (B n y))
      natural := by
        intro n m u y
        apply (E n).injective
        calc
          _ = X'.pull u (H.g.app m (B m y)) := by
            rw [← hE n m u, (E m).apply_symm_apply]
          _ = H.g.app n (Y'.pull u (B m y)) := H.g.natural u (B m y)
          _ = _ := by rw [hB n m u y, (E n).apply_symm_apply] }
  have hg (n : ℕ) (y : Y.obj n) : E n (g.app n y) = H.g.app n (B n y) :=
    (E n).apply_symm_apply _
  refine ⟨g, ?_, ?_⟩
  · refine conjugateHomotopyRead31 E hE ?_ ?_ H.left
    · intro n x
      change H.g.app n (f'.app n (E n x)) = E n (g.app n (f.app n x))
      exact (congrArg (H.g.app n) (hf n x)).trans (hg n _).symm
    · intro n x
      rfl
  · refine conjugateHomotopyRead31 B hB ?_ ?_ H.right
    · intro n y
      change f'.app n (H.g.app n (B n y)) = B n (f.app n (g.app n y))
      exact (congrArg (f'.app n) (hg n y).symm).trans (hf n _)
    · intro n y
      rfl

#print axioms inverseOfDegreewiseConjugation31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.DR.Simplicial

namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open DR.Simplicial

variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {P : Palette k I} {W : ℕ}

/-- Only the exact compatible-window Taylor map can be the input here.
For it, the theorem to be imported is DR Thm. 2.2, not vertex-wise
existence of a different equivalence. -/
theorem nativeTaylorInverse_ofFlat31 (o : Weight.Labels I) (T : Series P W)
    (hs : Swap T) (hc : Core T o)
    (hDR : Nonempty (Inverse (nativeTaylorFlatMap31 o T hs hc))) :
    Nonempty (Inverse (mcMap o T hs hc)) := by
  obtain ⟨H⟩ := hDR
  let A := polyOps k o W
  let B := hochOps P W
  let f := mcMap o T hs hc
  let f' := nativeTaylorFlatMap31 o T hs hc
  have h (n : ℕ) (x : (polyMC k o W).obj n) :
      f'.app n (A.completedMC n x) = B.completedMC n (f.app n x) := by
    change B.completedMC n (f.app n ((A.completedMC n).symm (A.completedMC n x))) =
      B.completedMC n (f.app n x)
    rw [(A.completedMC n).symm_apply_apply x]
  exact ⟨inverseOfDegreewiseConjugation31
    (fun n => A.completedMC n) (fun n => B.completedMC n)
    (fun _ _ u x => (A.flatMCCompare31).natural u x)
    (fun _ _ u y => (B.flatMCCompare31).natural u y)
    (f:=f) (f':=f') h H⟩

#print axioms nativeTaylorInverse_ofFlat31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
