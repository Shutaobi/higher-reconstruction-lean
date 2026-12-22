import HigherReconstruction.BarCoderivation

/-! Actual coefficient support for the double application of a graded
word map. The constituent degree is an integer; no parity argument or
source-square hypothesis is used. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
universe u
variable {k A : Type u} [Field k] (g : A → ℤ)

theorem originalWordMap_onHomogeneous31 (B : Words k A →ₗ[k] Words k A) (r : ℤ)
    (hB : ∀ w, B (word w) ∈ Homogeneous k g (degree g w+r))
    {j : ℤ} {x : Words k A} (hx : x ∈ Homogeneous k g j) :
    B x ∈ Homogeneous k g (j+r) := by
  apply map_mem_of_single B x
  intro a ha
  have h : degree g (FreeMonoid.toList a) = j :=
    (Finsupp.mem_supported k x).mp hx ha
  change B (word (FreeMonoid.toList a)) ∈ Homogeneous k g (j+r)
  rw [← h]
  exact hB _

theorem originalCorestrict_supportGrade31 {j : ℤ} {x : Words k A}
    (hx : x ∈ Homogeneous k g j) (a : A) (ha : a ∈ (corestrict x).support) :
    g a = j := by
  have hn : corestrict x a ≠ 0 := Finsupp.mem_support_iff.mp ha
  rw [corestrict_coeff,coeff_eval] at hn
  have hs : FreeMonoid.ofList [a] ∈ x.support := Finsupp.mem_support_iff.mpr hn
  have h := (Finsupp.mem_supported k x).mp hx hs
  change degree g [a] = j at h
  simpa [degree] using h

theorem originalWordSquare_corestrictGrade31 (B : Words k A →ₗ[k] Words k A)
    (hB : ∀ w, B (word w) ∈ Homogeneous k g (degree g w+1))
    (w : List A) (a : A) (ha : a ∈ (corestrict ((B.comp B) (word w))).support) :
    g a = degree g w+2 := by
  have h : B (B (word w)) ∈ Homogeneous k g (degree g w+2) := by
    rw [show degree g w+2 = (degree g w+1)+1 by omega]
    exact originalWordMap_onHomogeneous31 g B 1 hB (hB w)
  change a ∈ (corestrict (B (B (word w)))).support at ha
  exact originalCorestrict_supportGrade31 g h a ha

#print axioms originalWordMap_onHomogeneous31
#print axioms originalCorestrict_supportGrade31
#print axioms originalWordSquare_corestrictGrade31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
