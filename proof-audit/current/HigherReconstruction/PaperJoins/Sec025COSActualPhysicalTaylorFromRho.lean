import HigherReconstruction.PaperJoins.Sec025COSActualVertexwisePhysicalFunctor

/-! The first cogenerator of a genuine degree-zero, endpoint-preserving
physical bar map already has its required single grid cell as support.
Use that projection to DEFINE all suspended Hom rows; an independent
Taylor family and a separate "first" compatibility witness are unnecessary. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
open PointRecovery PointRecovery.Morita BarTriangular BarVariation BarCoderivation HHBarMap
open scoped Classical
variable {k A O : Type} [Field k] {C : Category.{0,0,1} k} {objects : O → C.Obj}
  {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}

theorem actualCOS_positive_cogenerator_in_cell21 (D : Grid C objects)
    (i j : O) (t : ℤ) (v : ActualPositiveHom21 k D.inc i j)
    (graded : ∀ a ∈ v.support, degree D.g a.val = t) :
    D.supported i j (t+1)
      (corestrict (originalPositiveIntoWords21 k D.inc i j v)) := by
  let T := (corestrict : Words k D.Key →ₗ[k] Letters k D.Key).comp
    (originalPositiveIntoWords21 k D.inc i j)
  let S := Finsupp.supported k k {b : D.Key | b.1 = (i,j,t+1)}
  have atom (a : OriginalPositivePath21 D.inc i j) (hg : degree D.g a.val = t) :
      T (Finsupp.single a (1:k)) ∈ S := by
    change corestrict (originalPositiveIntoWords21 k D.inc i j (Finsupp.single a (1:k))) ∈ S
    rw [originalPositiveIntoWords_atom21,corestrict_word]
    rcases a with ⟨w,p,ne⟩
    cases w with
    | nil => exact (ne rfl).elim
    | cons b w =>
      cases w with
      | cons c w => exact S.zero_mem
      | nil =>
        let p₀ : D.inc.Path (D.inc.source b) (D.inc.target b) [b] :=
          .cons rfl rfl (.nil _)
        obtain ⟨hs,ht⟩ := ends p₀ p (by simp)
        have hd : D.g b = t := by simpa [degree] using hg
        have tag : b.1 = (i,j,t+1) := by
          apply Prod.ext
          · exact hs
          · apply Prod.ext
            · exact ht
            · change b.1.2.2 - 1 = t at hd
              change b.1.2.2 = t+1
              omega
        exact Finsupp.single_mem_supported k _ tag
  have dec : (∑ a ∈ v.support, Finsupp.single a (v a)) = v := Finsupp.sum_single v
  have h : T v ∈ S := by
    rw [←dec,map_sum]
    apply S.sum_mem
    intro a ha
    have one : Finsupp.single a (v a) = v a • Finsupp.single a (1:k) := by simp
    rw [one,map_smul]
    exact S.smul_mem _ (atom a (graded a ha))
  exact fun b hb => (Finsupp.mem_supported k _).mp h hb

def actualCOS_directPhysicalRows21 (D : Grid C objects) (g : A → ℤ)
    (rho : PhysicalPositiveRho21 k H D.inc) : HomRows H g C objects :=
  fun w i j p ne => D.read i j (degree g w+1)
    (corestrict (originalPositiveIntoWords21 k D.inc i j
      (rho i j (Finsupp.single ⟨w,p,ne⟩ 1))))

/-- This is ordinary degree zero on the homogeneous positive bar summands,
not a comparison of Taylor values, arbitrary off-path extensions or
the desired chain condition. The endpoint tag already comes from the domain. -/
def actualCOSPhysicalDegreeZero21 (D : Grid C objects) (g : A → ℤ)
    (rho : PhysicalPositiveRho21 k H D.inc) : Prop :=
  ∀ (i j : O) (a : OriginalPositivePath21 H i j),
    ∀ b ∈ (rho i j (Finsupp.single a 1)).support, degree D.g b.val = degree g a.val

theorem actualCOS_directPhysicalRows_read21 (D : Grid C objects)
    (rho : PhysicalPositiveRho21 k H D.inc) (gr : actualCOSPhysicalDegreeZero21 D g rho)
    {i j : O} {w : List A} (p : H.Path i j w) (ne : w ≠ []) :
    corestrict (actualCOSPhysicalOutput21 H D.inc rho w) = encode D (actualCOS_directPhysicalRows21 D g rho) w := by
  rw [actualCOSPhysicalOutput_on21 H D.inc rho p ne,encode_on D _ p ne]
  exact (D.put_read (actualCOS_positive_cogenerator_in_cell21 D i j (degree g w)
    (rho i j (Finsupp.single ⟨w,p,ne⟩ 1)) (gr i j ⟨w,p,ne⟩))).symm

theorem actualCOS_dg_from_one_graded_physical_map21 (D : Grid C objects) (W : Objectwise H g u m)
    (rho : PhysicalPositiveRho21 k H D.inc) (gr : actualCOSPhysicalDegreeZero21 D g rho)
    (chain : ∀ i j, (rho i j).comp (actualPositiveSignedBar21 H g m i j) =
      (actualPositiveSignedBar21 D.inc D.g D.raw i j).comp (rho i j))
    (coal : ∀ i j, (actualCOSColoredCoproduct21 k D.inc i j).comp (rho i j) =
      (actualCOSColoredCutMap21 H D.inc rho i j).comp (actualCOSColoredCoproduct21 k H i j))
    {i j : O} {w : List A} (p : H.Path i j w) (ne : w ≠ []) :
    expand (encode D (actualCOS_directPhysicalRows21 D g rho)) (insertionBar g (-m) (word w)) =
      insertionBar D.g (-D.raw) (expand (encode D (actualCOS_directPhysicalRows21 D g rho)) (word w)) :=
  actualCOS_dg_from_same_vertexwise_codata21 D W _ rho (actualCOS_directPhysicalRows_read21 D rho gr) chain coal p ne

#print axioms actualCOS_positive_cogenerator_in_cell21
#print axioms actualCOS_directPhysicalRows_read21
#print axioms actualCOS_dg_from_one_graded_physical_map21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
end