import HigherReconstruction.PaperJoins.Sec051OriginalPeifferLHTransfer
import HigherReconstruction.HHPrimitiveWindow
import HigherReconstruction.PeifferFullBoth

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.MinimalIngress
open BarTriangular BarCoderivation BarVariation BarStageRestriction HHBarMap HHBarMap.DGSide HHPrimitive
universe u
variable {k : Type u} [Field k]

private theorem homogeneous_single53 {C : ℤ → Type u} [∀ i, AddCommGroup (C i)]
    {i n : ℤ} (e : i = n) (z : C i) :
    (DFinsupp.single i z : Π₀ j, C j) =
      DFinsupp.single n ((DFinsupp.single i z : Π₀ j, C j) n) := by
  subst i
  rw [DFinsupp.single_eq_same]

/-- The chosen cohomology marking respects an entire finitely supported
homogeneous vector, not just the chosen generators of the minimal model. -/
private theorem mark_homogeneous53 {X : Anchor.Live k} {P : Anchor.Local.Coordinates X}
    (F : Anchor.Local.Fibre P) (n : ℤ) (x : Letters k F.frame.I)
    (hx : ∀ a ∈ x.support, F.frame.wt a + 1 = n) :
    F.frame.mark x = DFinsupp.single n ((F.frame.mark x) n) := by
  let s : Set F.frame.I := {a | F.frame.wt a + 1 = n}
  let H := fun j : ℤ => COS.H X.val j
  let t : (Π₀ j, H j) →ₗ[k] Π₀ j, H j :=
    LinearMap.id - (DFinsupp.lsingle (R := k) (M := H) n).comp (DFinsupp.lapply n)
  let N := LinearMap.ker (t.comp F.frame.mark.toLinearMap)
  have incl : Finsupp.supported k k s ≤ N := by
    rw [Finsupp.supported_eq_span_single]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨z, hz⟩ := F.grade i
    change F.frame.mark (Finsupp.single i 1) -
      DFinsupp.single n ((F.frame.mark (Finsupp.single i 1)) n) = 0
    rw [hz]
    exact sub_eq_zero.mpr (homogeneous_single53 hi z)
  have hx' : x ∈ Finsupp.supported k k s := by
    intro i hi
    exact hx i hi
  exact sub_eq_zero.mp (show t (F.frame.mark x) = 0 from incl hx')

variable {Λ : Type u} [Ring Λ] [Algebra k Λ] (W : HAdjoin.Data k Λ)
    [Nontrivial W.words.fragment.H0] (F : Anchor.Local.Fibre (originalPeifferCoordinates51 W))

/-- This is precisely the existing Cut.model on this very LH fibre. -/
abbrev originalFirstCut53 :=
  Cut.model (originalPeifferMinimal51 W F) F.minimal.unary (show (-2 : ℤ) ≤ -1 by decide)

/-- Read the *whole* coefficient of every nonempty word of the actual cutoff.
In a retained output degree this is the same uncut F.m with its same marking;
below degree -1 the coefficient vanishes. -/
theorem originalCutRow_mark53 (w : List (Cut.Index F.frame.wt (-2))) (ne : w ≠ []) :
    F.frame.mark (Cut.raw k F.frame.wt (-2) ((originalFirstCut53 W F).m w)) =
      let n := degree (Cut.grade F.frame.wt (-2)) w + 2
      if (-1 : ℤ) ≤ n then
        DFinsupp.single n ((F.frame.mark (F.m (w.map Subtype.val))) n)
      else 0 := by
  let v := F.m (w.map Subtype.val)
  let g := degree (Cut.grade F.frame.wt (-2)) w
  have gv (i : F.frame.I) (hi : i ∈ v.support) : F.frame.wt i = g + 1 := by
    have e := (originalPeifferMinimal51 W F).grade (w.map Subtype.val)
      (fun h => ne (List.map_eq_nil_iff.mp h)) i hi
    change F.frame.wt i = degree F.frame.wt (w.map Subtype.val) + 1 at e
    rw [Cut.degree_map] at e
    exact e
  change F.frame.mark (Cut.raw k F.frame.wt (-2) (Cut.clip k F.frame.wt (-2) v)) =
    if (-1 : ℤ) ≤ g + 2 then DFinsupp.single (g + 2) ((F.frame.mark v) (g + 2)) else 0
  rw [show Cut.raw k F.frame.wt (-2) (Cut.clip k F.frame.wt (-2) v) =
      letterCut F.frame.wt (-2) v from LinearMap.congr_fun (Cut.raw_clip F.frame.wt (-2)) v]
  by_cases h : (-1 : ℤ) ≤ g + 2
  · rw [if_pos h, letterCut_fixed _ _ _ (fun i hi => by have := gv i hi; omega)]
    exact mark_homogeneous53 F _ _ (fun i hi => by have := gv i hi; omega)
  · rw [if_neg h, letterCut_killed _ _ _ (fun i hi => by have := gv i hi; omega), map_zero]

/-- The entire signed binary row of the actual minimal first window, in original
cohomology coordinates: no odd component and minus the original A-product. -/
theorem originalCutEvenBinary53 (a b : Cut.Index F.frame.wt (-2))
    (ha : F.frame.wt a.val = -1) (hb : F.frame.wt b.val = -1) :
    F.frame.mark (Cut.raw k F.frame.wt (-2) ((originalFirstCut53 W F).m [a,b])) =
      DFinsupp.single 0 ((fullH0 W).symm
        (-((originalPeifferMinimal51 W F).proj (Finsupp.single a.val 1) *
           (originalPeifferMinimal51 W F).proj (Finsupp.single b.val 1)))) := by
  have hd : degree (Cut.grade F.frame.wt (-2)) [a,b] + 2 = 0 := by
    simp [degree, Cut.grade, ha, hb]
  have e := originalCutRow_mark53 W F [a,b] (by simp)
  dsimp only at e
  rw [hd, if_pos (by decide : (-1 : ℤ) ≤ 0)] at e
  refine e.trans (congrArg (fun x : COS.H (full W) 0 => DFinsupp.single 0 x) ?_)
  apply (fullH0 W).injective
  rw [LinearEquiv.apply_symm_apply]
  exact (originalPeifferFirstProjection51 W F (F.m [a.val,b.val])).symm.trans
    ((originalPeifferMinimal51 W F).projPair a.val b.val ha hb)

#print axioms originalCutRow_mark53
#print axioms originalCutEvenBinary53
end HigherReconstruction.PeifferBar.Adjoined.MinimalIngress
