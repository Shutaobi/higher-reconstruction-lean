import HigherReconstruction.PaperJoins.Sec051OriginalPeifferLocalLHIngress

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.MinimalIngress

open BarTriangular BarCoderivation BarVariation HHBarMap HHBarMap.DGSide HHPrimitive
universe u
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]

/-- Same chosen raw graded basis and the same signed unary/binary operations. -/
theorem originalPeifferRawOperations51 (w : List (basis W).I) :
    (originalPeifferCoordinates51 W).raw w = (basis W).raw.m w := by
  match w with
  | [] => rfl
  | [a] =>
    apply (basis W).ev.injective
    change (originalPeifferCoordinates51 W).r ((originalPeifferCoordinates51 W).raw [a]) =
      (basis W).ev ((basis W).raw.m [a])
    rw [(originalPeifferCoordinates51 W).raw_one, (basis W).unary, (basis W).ev_single]
    rfl
  | [a,b] =>
    apply (basis W).ev.injective
    change (originalPeifferCoordinates51 W).r ((originalPeifferCoordinates51 W).raw [a,b]) =
      (basis W).ev ((basis W).raw.m [a,b])
    simp only [(originalPeifferCoordinates51 W).raw_two, (basis W).binary, (basis W).ev_single,
      originalPeifferWeight51]
    rfl
  | _ :: _ :: _ :: _ => rfl

theorem originalPeifferRawBar51 :
    (originalPeifferCoordinates51 W).differential = ((basis W).model (augmentation W)).b := by
  change insertionBar (originalPeifferCoordinates51 W).w (originalPeifferCoordinates51 W).raw =
    insertionBar (basis W).g (basis W).raw.m
  rw [show (originalPeifferCoordinates51 W).w = (basis W).g from funext (originalPeifferWeight51 W),
    show (originalPeifferCoordinates51 W).raw = (basis W).raw.m from funext (originalPeifferRawOperations51 W)]

/-- The marked basis of the minimal fibre cannot carry positive ordinary degree:
its nonzero homogeneous columns lie in H*(the original nonpositive dg algebra). -/
theorem originalPeifferMinimalNonpositive51 (F : Anchor.Local.Fibre (originalPeifferCoordinates51 W))
    (a : F.frame.I) : F.frame.wt a ≤ -1 := by
  by_contra hn
  have hp : 0 < F.frame.wt a + 1 := by omega
  obtain ⟨v, hv⟩ := F.grade a
  have vz : v = 0 := by
    obtain ⟨c,rfl⟩ := (At.boundaries (full W).W (full W).d (F.frame.wt a+1)).mkQ_surjective v
    have cv : c.val ∈ (full W).W (F.frame.wt a+1) := c.property.1
    rw [full_nonpositive W _ hp, Submodule.mem_bot] at cv
    have cz : c = 0 := Subtype.ext cv
    rw [cz,map_zero]
  have nul : (Finsupp.single a (1:k)) = 0 := by
    apply F.frame.mark.injective
    rw [hv, vz, DFinsupp.single_zero, map_zero]
  have atA := congrArg (fun v : F.frame.I →₀ k => v a) nul
  exact (one_ne_zero : (1 : k) ≠ 0) (by
    simpa only [Finsupp.single_eq_same, Finsupp.zero_apply] using atA)

#print axioms originalPeifferRawBar51
#print axioms originalPeifferMinimalNonpositive51
end HigherReconstruction.PeifferBar.Adjoined.MinimalIngress
