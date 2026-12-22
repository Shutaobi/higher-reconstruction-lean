import HigherReconstruction.PaperJoins.Sec025COSActualPhysicalTaylorFromRho

/-! Turn the actual degreewise maps on the positive suspended Hom blocks of
a graded functor into ONE physical map. A finite input has finite support;
the construction does not use finite-dimensionality, arbitrary embeddings,
an independent ungraded map, or a comparison with native Taylor series. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
open PointRecovery PointRecovery.Morita BarTriangular BarVariation BarCoderivation
open scoped Classical
variable {k A B O : Type} [Field k]

def actualPositiveDegreeSlice21 (k : Type) [Field k] (H : Incidence A O) (g : A → ℤ)
    (i j : O) (n : ℤ) : Submodule k (ActualPositiveHom21 k H i j) :=
  Finsupp.supported k k {w : OriginalPositivePath21 H i j | degree g w.val = n}

def actualPositiveSliceAtom21 (k : Type) [Field k] (H : Incidence A O) (g : A → ℤ)
    (i j : O) (w : OriginalPositivePath21 H i j) :
    actualPositiveDegreeSlice21 k H g i j (degree g w.val) :=
  ⟨Finsupp.single w 1,Finsupp.single_mem_supported k _ rfl⟩

variable (H : Incidence A O) (G : Incidence B O) (g : A → ℤ) (h : B → ℤ)
  (r : ∀ (i j : O) (n : ℤ), actualPositiveDegreeSlice21 k H g i j n →ₗ[k]
    actualPositiveDegreeSlice21 k G h i j n)

def originalCOS_totalizePositive21 : PhysicalPositiveRho21 k H G := fun i j =>
  Finsupp.linearCombination k (fun w : OriginalPositivePath21 H i j =>
    (r i j (degree g w.val) (actualPositiveSliceAtom21 k H g i j w)).val)

theorem originalCOS_totalizePositive_atom21 (i j : O) (a : OriginalPositivePath21 H i j) :
    originalCOS_totalizePositive21 H G g h r i j (Finsupp.single a 1) =
      (r i j (degree g a.val) (actualPositiveSliceAtom21 k H g i j a)).val := by
  change (Finsupp.linearCombination k _) (Finsupp.single a (1:k)) = _
  rw [Finsupp.linearCombination_single,one_smul]

/-- AGREEMENT with each supplied homogeneous map on its entire actual
Hom, not merely on chosen letters. -/
theorem originalCOS_totalizePositive_slice21 (i j : O) (n : ℤ)
    (x : actualPositiveDegreeSlice21 k H g i j n) :
    originalCOS_totalizePositive21 H G g h r i j x.val = (r i j n x).val := by
  let V := actualPositiveDegreeSlice21 k H g i j n
  let U := actualPositiveDegreeSlice21 k G h i j n
  let M := originalCOS_totalizePositive21 H G g h r i j
  let rep := Finsupp.supportedEquivFinsupp (R:=k) (M:=k)
    {w : OriginalPositivePath21 H i j | degree g w.val=n}
  have criterion : (M.comp V.subtype).comp rep.symm.toLinearMap =
      (U.subtype.comp (r i j n)).comp rep.symm.toLinearMap := by
    apply Finsupp.lhom_ext
    intro a c
    have one : Finsupp.single a c = c • Finsupp.single a (1:k) := by simp
    have base : ((M.comp V.subtype).comp rep.symm.toLinearMap) (Finsupp.single a (1:k)) =
        ((U.subtype.comp (r i j n)).comp rep.symm.toLinearMap) (Finsupp.single a 1) := by
      obtain ⟨w,hw⟩ := a
      change degree g w.val = n at hw
      subst n
      have ew : rep.symm (Finsupp.single ⟨w,rfl⟩ (1:k)) = actualPositiveSliceAtom21 k H g i j w := by
        apply Subtype.ext
        exact Finsupp.supportedEquivFinsupp_symm_single (R:=k)
          {a : OriginalPositivePath21 H i j | degree g a.val=degree g w.val} ⟨w,rfl⟩ (1:k)
      change M ((rep.symm (Finsupp.single ⟨w,rfl⟩ 1)).val) =
        (r i j (degree g w.val) (rep.symm (Finsupp.single ⟨w,rfl⟩ 1))).val
      rw [ew]
      exact originalCOS_totalizePositive_atom21 H G g h r i j w
    rw [one]
    simpa only [map_smul] using congrArg (fun y : ActualPositiveHom21 k G i j => c • y) base
  have z := LinearMap.congr_fun criterion (rep x)
  change M ((rep.symm (rep x)).val) = (r i j n (rep.symm (rep x))).val at z
  rw [rep.symm_apply_apply] at z
  exact z

theorem originalCOS_totalizePositive_homogeneous21 (i j : O) (a : OriginalPositivePath21 H i j) :
    ∀ b ∈ (originalCOS_totalizePositive21 H G g h r i j (Finsupp.single a 1)).support,
      degree h b.val = degree g a.val := by
  rw [originalCOS_totalizePositive_atom21]
  exact fun b hb => (Finsupp.mem_supported k _).mp
    (r i j _ (actualPositiveSliceAtom21 k H g i j a)).property hb

#print axioms originalCOS_totalizePositive_slice21
#print axioms originalCOS_totalizePositive_homogeneous21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
end