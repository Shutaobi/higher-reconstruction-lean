import HigherReconstruction.PaperJoins.Sec053OriginalLHOddUnaryPhysicalMark
import HigherReconstruction.PaperJoins.Sec053OriginalLHThreeEvenWindowVectors

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.MinimalIngress
open BarTriangular HHBarMap HHPrimitive
universe u
variable {k : Type u} [Field k]

private theorem atOnlyMinusOne53 (X : COS.AlgebraDG k) {n : ℤ} (hn : n = -1)
    (v : COS.H X n) :
    (DFinsupp.single n v : Π₀ j : ℤ, COS.H X j) =
      DFinsupp.single (-1) ((DFinsupp.single n v : Π₀ j : ℤ, COS.H X j) (-1)) := by
  subst n
  rw [DFinsupp.single_eq_same]

variable {Λ : Type u} [Ring Λ] [Algebra k Λ] (W : HAdjoin.Data k Λ)
  [Nontrivial W.words.fragment.H0] (F : Anchor.Local.Fibre (originalPeifferCoordinates51 W))

/-- In the actual transfer frame, a vector supported on suspended weight −2 has
only its ordinary −1 cohomology component. We do not choose a new odd basis. -/
theorem originalLHSourceOddMarkPure53 (y : Letters k F.frame.I)
    (hy : y ∈ Finsupp.supported k k {i : F.frame.I | F.frame.wt i = -2}) :
    F.frame.mark y = DFinsupp.single (-1) ((F.frame.mark y) (-1)) := by
  classical
  let X : Anchor.Live k := originalPeifferLive51 W
  let mark : Letters k F.frame.I ≃ₗ[k] (Π₀ n : ℤ, COS.H X.val n) := F.frame.mark
  let P : (Π₀ n : ℤ, COS.H X.val n) →ₗ[k] (Π₀ n : ℤ, COS.H X.val n) :=
    (DFinsupp.lsingle (R:=k) (M:=fun n : ℤ => COS.H X.val n) (-1)).comp (DFinsupp.lapply (-1))
  let N : Letters k F.frame.I →ₗ[k] (Π₀ n : ℤ, COS.H X.val n) :=
    P.comp mark.toLinearMap
  let S : Submodule k (Letters k F.frame.I) := {
    carrier := {x | mark x = N x}
    zero_mem' := (map_zero mark).trans (map_zero N).symm
    add_mem' := by
      intro x z hx hz
      change mark x = N x at hx
      change mark z = N z at hz
      change mark (x + z) = N (x + z)
      simp only [map_add, hx, hz]
    smul_mem' := by
      intro c x hx
      change mark x = N x at hx
      change mark (c • x) = N (c • x)
      simp only [map_smul, hx]
  }
  have le : Finsupp.supported k k {i : F.frame.I | F.frame.wt i = -2} ≤ S := by
    rw [Finsupp.supported_eq_span_single]
    apply Submodule.span_le.mpr
    rintro x ⟨i,hi,rfl⟩
    change F.frame.mark (Finsupp.single i 1) =
      DFinsupp.single (-1) ((F.frame.mark (Finsupp.single i 1)) (-1))
    obtain ⟨v,hv⟩ := F.grade i
    rw [hv]
    change F.frame.wt i = -2 at hi
    exact atOnlyMinusOne53 X.val (by omega) v
  exact (le hy : mark y = N y)

/-- The inverse of the original odd class map reads the actual unary Taylor
value of this y modulo original incoming boundaries, on all supported vectors. -/
theorem originalLHOddUnaryFromSource53 (y : Letters k F.frame.I)
    (hy : y ∈ Finsupp.supported k k {i : F.frame.I | F.frame.wt i = -2}) :
    W.words.π (W.out1 ((basis W).ev (unary F.up.f y))) =
      ((fullHminus W).symm ((F.frame.mark y) (-1))).val := by
  let b := (fullHminus W).symm ((F.frame.mark y) (-1))
  have hb : fullHminus W b = (F.frame.mark y) (-1) :=
    (fullHminus W).apply_symm_apply _
  have undo : F.frame.mark.symm (DFinsupp.single (-1) (fullHminus W b)) = y := by
    apply F.frame.mark.injective
    rw [F.frame.mark.apply_symm_apply,hb]
    exact (originalLHSourceOddMarkPure53 W F y hy).symm
  have h := originalLHOddUnaryPhysicalMark53 W F b
  rw [undo] at h
  exact h

/-- The ordinary ternary scalar on the *chosen* model, still in the genuine
odd kernel before the prescribed identification of this kernel with omega.
The minus is the three-even ordinary desuspension, not the Peiffer choice. -/
def originalLHFirstOddTernary53
    (x y z : Finsupp.supported k k {i : F.frame.I | F.frame.wt i = -1}) :
    LinearMap.ker (balanced W).bd :=
  -((fullHminus W).symm ((F.frame.mark
    (BarVariation.taylor F.m (letter x.val * letter y.val * letter z.val))) (-1)))

theorem originalLHFirstOddTernary_read53
    (x y z : Finsupp.supported k k {i : F.frame.I | F.frame.wt i = -1}) :
    (originalLHFirstOddTernary53 W F x y z).val =
      -(W.words.π (W.out1 ((basis W).ev (unary F.up.f
        (BarVariation.taylor F.m (letter x.val * letter y.val * letter z.val)))))) := by
  exact (congrArg Neg.neg (originalLHOddUnaryFromSource53 W F _
    (originalLHThreeEvenWindowOddSupport53 W F x y z))).symm

#print axioms originalLHFirstOddTernary_read53

#print axioms originalLHOddUnaryFromSource53
end HigherReconstruction.PeifferBar.Adjoined.MinimalIngress
