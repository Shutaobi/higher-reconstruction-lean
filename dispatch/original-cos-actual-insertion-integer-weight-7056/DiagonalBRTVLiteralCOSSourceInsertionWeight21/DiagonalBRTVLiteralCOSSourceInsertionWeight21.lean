import HigherReconstruction.PeifferCountUnary

/-! Exact integer support of the original suspended insertion. This
uses the Minimal.grade row at the actual middle word of each actual
insertion site. It does not use Minimal.square or descend a map. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation
variable {k : Type} [Field k] {J : ℤ → Type} {m : Ops k (Sigma J)}

theorem cosOriginalInsertAt_grade21 (hm : ContactDescent.Small.Minimal (susp J) m)
    {w l c r : List (Sigma J)} (hi : (l,c,r) ∈ insertionSites w) :
    insertAt (susp J) m (l,c,r) ∈
      BarTriangular.Homogeneous k (susp J) (degree (susp J) w + 1) := by
  have hflat := (mem_insertionSites.mp hi).1
  have hc : letter (m c) ∈
      BarTriangular.Homogeneous k (susp J) (degree (susp J) c + 1) :=
    letter_grade (hm.grade c)
  have hp := grade_mul (grade_mul (word_grade (k:=k) (susp J) l) hc)
    (word_grade (k:=k) (susp J) r)
  have e : degree (susp J) l + (degree (susp J) c + 1) + degree (susp J) r =
      degree (susp J) w + 1 := by
    rw [← hflat,degree_append,degree_append]
    omega
  rw [e] at hp
  exact (BarTriangular.Homogeneous k (susp J) _).smul_mem _ hp

theorem cosOriginalInsertion_grade21 (hm : ContactDescent.Small.Minimal (susp J) m)
    (w : List (Sigma J)) :
    insertionBar (susp J) m (word w) ∈
      BarTriangular.Homogeneous k (susp J) (degree (susp J) w + 1) := by
  rw [insertionBar_word]
  have each : ∀ s ∈ insertionSites w,
      insertAt (susp J) m s ∈ BarTriangular.Homogeneous k (susp J) (degree (susp J) w + 1) := by
    rintro ⟨l,c,r⟩ hs
    exact cosOriginalInsertAt_grade21 hm hs
  generalize insertionSites w = sites at each ⊢
  induction sites with
  | nil => simp
  | cons s ss ih =>
    exact (BarTriangular.Homogeneous k (susp J) _).add_mem
      (each s List.mem_cons_self) (ih fun t ht => each t (List.mem_cons_of_mem _ ht))

theorem cosOriginalInsertion_coeff_grade21 (hm : ContactDescent.Small.Minimal (susp J) m)
    (w : List (Sigma J)) (i : FreeMonoid (Sigma J))
    (hi : i ∈ (insertionBar (susp J) m (word w)).support) :
    degree (susp J) (FreeMonoid.toList i) = degree (susp J) w + 1 :=
  (Finsupp.mem_supported k _).mp (cosOriginalInsertion_grade21 hm w) i hi

#print axioms cosOriginalInsertAt_grade21
#print axioms cosOriginalInsertion_grade21
#print axioms cosOriginalInsertion_coeff_grade21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
