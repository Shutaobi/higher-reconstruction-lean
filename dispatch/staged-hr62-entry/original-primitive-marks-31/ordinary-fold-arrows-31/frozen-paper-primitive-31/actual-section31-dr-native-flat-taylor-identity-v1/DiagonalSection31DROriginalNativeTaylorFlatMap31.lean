import HigherReconstruction.DiagonalSection31DROriginalCompletedFlatPull31
import HigherReconstruction.HRFormsVisible

/-! The actual Taylor arrow on the compatible finite-window MC model.
The inverse in the definition of its value is only the already proved
coordinate equivalence `completedMC` in a single simplicial degree.
This neither assumes nor constructs a homotopy inverse to Taylor.
For any proposed map on the flat objects, its same-arrow criterion
tests the actual canonical Taylor polynomial on every cut. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open DR.Simplicial
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {P : Palette k I} {W : ℕ}
variable (o : Weight.Labels I) (T : Series P W) (hs : Swap T) (hc : Core T o)

def nativeTaylorFlatMap31 :
    Map ((polyOps k o W).flatMCSet31) ((hochOps P W).flatMCSet31) where
  app n z := (hochOps P W).completedMC n
    ((mcMap o T hs hc).app n (((polyOps k o W).completedMC n).symm z))
  natural := by
    intro n m u z
    let A := polyOps k o W
    let B := hochOps P W
    let f := mcMap o T hs hc
    let a := A.completedMC n
    let b := A.completedMC m
    let c := B.completedMC n
    let d := B.completedMC m
    let x := b.symm z
    change B.flatMCSet31.pull u (d (f.app m x)) =
      c (f.app n (a.symm (A.flatMCSet31.pull u z)))
    have he : A.flatMCSet31.pull u (b x) = a ((polyMC k o W).pull u x) :=
      (A.flatMCCompare31).natural u x
    have hsrc : a.symm (A.flatMCSet31.pull u z) = (polyMC k o W).pull u x := by
      have eh : b x = z := b.apply_symm_apply z
      rw [← eh, he, a.symm_apply_apply]
    rw [hsrc]
    have ht : B.flatMCSet31.pull u (d (f.app m x)) =
        c ((hochMC P W).pull u (f.app m x)) :=
      (B.flatMCCompare31).natural u (f.app m x)
    exact ht.trans (congrArg c (f.natural u x))

theorem nativeTaylorFlatMap_cut31 (n m : ℕ) (z : ((polyOps k o W).flatMCSet31).obj n) :
    (hochOps P W).showCut (((nativeTaylorFlatMap31 o T hs hc).app n z).val.val m) =
      layerFormula o T (z.val.val m) := by
  let A := polyOps k o W
  let x := (A.completedMC n).symm z
  have e := congrArg
    (fun w : (A.flatMCSet31).obj n => w.val.val m) ((A.completedMC n).apply_symm_apply z)
  change ((A.completed n x.val).val m) = z.val.val m at e
  exact (mc_cut o T hs hc x m).trans (congrArg (layerFormula o T) e)

theorem nativeTaylorFlatMap_app_iff31 (n : ℕ) (z : ((polyOps k o W).flatMCSet31).obj n)
    (w : ((hochOps P W).flatMCSet31).obj n) :
    w = (nativeTaylorFlatMap31 o T hs hc).app n z ↔
      ∀ m, (hochOps P W).showCut (w.val.val m) = layerFormula o T (z.val.val m) := by
  constructor
  · intro e m
    rw [e]
    exact nativeTaylorFlatMap_cut31 o T hs hc n m z
  · intro he
    apply Subtype.ext
    apply Subtype.ext
    funext m
    apply visible_cut (hochOps P W) n m
    exact (he m).trans (nativeTaylorFlatMap_cut31 o T hs hc n m z).symm

#print axioms nativeTaylorFlatMap31
#print axioms nativeTaylorFlatMap_cut31
#print axioms nativeTaylorFlatMap_app_iff31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
