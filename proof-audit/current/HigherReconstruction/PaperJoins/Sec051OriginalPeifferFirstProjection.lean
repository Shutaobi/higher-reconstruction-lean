import HigherReconstruction.PaperJoins.Sec051OriginalPeifferLocalLHIngress

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.MinimalIngress

open BarTriangular BarCoderivation BarVariation HHBarMap HHBarMap.DGSide HHPrimitive
universe u

private theorem projectedCycles51 {k : Type u} [Field k] {X : Anchor.Live k}
    {A : Type u} [Ring A] [Algebra k A] (p : COS.Augmentation X.val A)
    (read₀ : COS.H X.val 0 →ₗ[k] A)
    (on₀ : ∀ z : Anchor.Local.Cy X 0,
      read₀ ((At.boundaries X.val.W X.val.d 0).mkQ z) = p.π z.val)
    (P : Anchor.Local.Coordinates X) :
    p.π.toLinearMap.comp (P.r.toLinearMap.comp (Anchor.Local.incl P.r)) =
      read₀.comp ((DFinsupp.lapply (R := k) 0).comp (Anchor.Local.quotient X)) := by
  apply DFinsupp.lhom_ext
  intro n z
  change p.π (P.r (Anchor.Local.incl P.r (DFinsupp.single n z))) =
    read₀ (Anchor.Local.quotient X (DFinsupp.single n z) 0)
  rw [Anchor.Local.incl_single, LinearEquiv.apply_symm_apply, Anchor.Local.quotient_single]
  by_cases hn : n = 0
  · subst n
    rw [DFinsupp.single_eq_same]
    exact (on₀ z).symm
  · rw [DFinsupp.single_eq_of_ne (Ne.symm hn), map_zero]
    exact p.lower hn z.property.1

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]

/-- The original raw projection on the actual first Taylor component reads exactly
the degree-zero component of the cohomology marking, even for inhomogeneous x. -/
theorem originalPeifferFirstProjection51 (F : Anchor.Local.Fibre (originalPeifferCoordinates51 W))
    (x : Letters k F.frame.I) :
    ((basis W).model (augmentation W)).proj (unary F.up.f x) =
      fullH0 W ((F.frame.mark x) 0) := by
  let X := originalPeifferLive51 W
  let P := originalPeifferCoordinates51 W
  let z := Anchor.Local.lift F.up.s F.frame x
  have h := LinearMap.congr_fun F.up.lift_read x
  change Anchor.Local.incl P.r z = unary F.up.f x at h
  have e := LinearMap.congr_fun
    (projectedCycles51 (X := X) (augmentation W) (fullH0 W).toLinearMap (fullH0_mk W) P) z
  change aug W (P.r (Anchor.Local.incl P.r z)) =
    fullH0 W ((Anchor.Local.quotient X z) 0) at e
  have hc := LinearMap.congr_fun (Anchor.Local.lift_class F.up.s F.frame F.up.mark) x
  change Anchor.Local.quotient X z = F.frame.mark x at hc
  change aug W (P.r (unary F.up.f x)) = _
  rw [← h]
  exact e.trans (congrArg (fun v : (Π₀ n : ℤ, COS.H X.val n) => fullH0 W (v 0)) hc)

#print axioms originalPeifferFirstProjection51
end HigherReconstruction.PeifferBar.Adjoined.MinimalIngress
