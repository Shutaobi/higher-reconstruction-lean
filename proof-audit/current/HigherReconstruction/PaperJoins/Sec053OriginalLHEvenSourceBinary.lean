import HigherReconstruction.PaperJoins.Sec053OriginalLHBinaryPhysicalDefect

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.MinimalIngress

open BarTriangular BarCoderivation BarVariation HHBarMap HHBarMap.DGSide HHPrimitive
universe u
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]
    (F : Anchor.Local.Fibre (originalPeifferCoordinates51 W))

/-- The inverse coordinates in the actual suspended weight -1 part of F.M. -/
def originalLHEvenSource53 : W.words.fragment.H0 →ₗ[k] Letters k F.frame.I :=
  (originalPeifferMinimal51 W F).zeroLetters.subtype.comp
    (LinearEquiv.ofBijective (originalPeifferMinimal51 W F).zeroCoordinates
      (originalPeifferZeroCoordinates51 W F)).symm.toLinearMap

theorem originalLHEvenSource_read53 (a : W.words.fragment.H0) :
    (originalPeifferMinimal51 W F).proj (originalLHEvenSource53 W F a) = a :=
  (LinearEquiv.ofBijective (originalPeifferMinimal51 W F).zeroCoordinates
    (originalPeifferZeroCoordinates51 W F)).apply_symm_apply a

theorem originalLHEvenSource_on53 (x : Letters k F.frame.I)
    (hx : x ∈ (originalPeifferMinimal51 W F).zeroLetters) :
    originalLHEvenSource53 W F ((originalPeifferMinimal51 W F).proj x) = x :=
  congrArg (fun y : (originalPeifferMinimal51 W F).zeroLetters => y.val)
    ((LinearEquiv.ofBijective (originalPeifferMinimal51 W F).zeroCoordinates
      (originalPeifferZeroCoordinates51 W F)).symm_apply_apply ⟨x,hx⟩)

theorem originalLHEvenSource_single53 (i : F.frame.I) (hi : F.frame.wt i = -1) :
    originalLHEvenSource53 W F
      ((originalPeifferMinimal51 W F).proj (Finsupp.single i 1)) = Finsupp.single i 1 := by
  apply originalLHEvenSource_on53
  apply ((originalPeifferMinimal51 W F).mem_zeroLetters _).mpr
  intro j hj
  exact (congrArg F.frame.wt ((Finsupp.mem_support_single j i (1:k)).mp hj).1).trans hi

theorem originalLHEvenSource_one53 :
    originalLHEvenSource53 W F 1 = Finsupp.single F.frame.unit 1 := by
  let M := originalPeifferMinimal51 W F
  have h : M.proj (Finsupp.single F.frame.unit (1:k)) = 1 := M.projUnit
  exact (congrArg (originalLHEvenSource53 W F) h.symm).trans
    (originalLHEvenSource_single53 W F F.frame.unit F.unit.degree)

/-- The original suspended binary output is the negative *actual* even-coordinate
vector for the product. This equality is before applying F-one or taking H0. -/
theorem originalLHEvenSource_binary53 (i j : F.frame.I)
    (hi : F.frame.wt i = -1) (hj : F.frame.wt j = -1) :
    F.m [i,j] = -originalLHEvenSource53 W F
      ((originalPeifferMinimal51 W F).proj (Finsupp.single i 1) *
       (originalPeifferMinimal51 W F).proj (Finsupp.single j 1)) := by
  let M := originalPeifferMinimal51 W F
  have hw : F.m [i,j] ∈ M.zeroLetters := by
    apply (M.mem_zeroLetters _).mpr
    intro b hb
    change F.frame.wt b = -1
    simpa [degree,hi,hj] using F.minimal.grade [i,j] b hb
  have read : M.proj (F.m [i,j]) =
      -(M.proj (Finsupp.single i 1) * M.proj (Finsupp.single j 1)) :=
    M.projPair i j hi hj
  calc
    F.m [i,j] = originalLHEvenSource53 W F (M.proj (F.m [i,j])) :=
      (originalLHEvenSource_on53 W F _ hw).symm
    _ = _ := by rw [read,map_neg]

#print axioms originalLHEvenSource_read53
#print axioms originalLHEvenSource_one53
#print axioms originalLHEvenSource_binary53
end HigherReconstruction.PeifferBar.Adjoined.MinimalIngress
end