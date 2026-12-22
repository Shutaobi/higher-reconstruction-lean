import HigherReconstruction.HHBCAnchorRead
import HigherReconstruction.DiagonalSelectedAnchor
/-! The incidence slice uses the actual rows of the shared outer model.
For minimal vertex models the inverse unary columns have zero homotopies. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells
open BarTriangular BarCoderivation BarVariation HHBarMap
open HHPrimitive.Anchor
universe u
variable {k A B O : Type u} [Field k] {H : Incidence A O} {t : O}
    {g : A → ℤ} {a : B → ℤ}
local notation "bdeg" => (g ∘ (Subtype.val : HomLabel H t t → A))
set_option maxHeartbeats 900000

def inverseUnary (e : Letters k B ≃ₗ[k] Letters k (HomLabel H t t)) :
    LinearInverse k B (HomLabel H t t) :=
  ⟨fun j => e.symm (Finsupp.single j 1),0,0⟩

theorem inverseUnary_valid
    (f : List B → Letters k (HomLabel H t t))
    (e : Letters k B ≃ₗ[k] Letters k (HomLabel H t t)) (he : unary f = e.toLinearMap)
    (hback : HHBarMap.Graded bdeg a (backTerms f e he))
    (m : Ops k B) (n : Ops k (HomLabel H t t))
    (hm : ∀ i, m [i]=0) (hn : ∀ j, n [j]=0) :
    (inverseUnary e).Valid a bdeg (fun i => m [i]) (fun j => n [j]) (fun i => f [i]) := by
  have hi : ∀ j, backTerms f e he [j] = e.symm (Finsupp.single j 1) := fun j =>
    (unary_single _ _).symm.trans (LinearMap.congr_fun (back_first f e he) _)
  have l : lin (inverseUnary e).back = e.symm.toLinearMap := by
    apply Finsupp.lhom_ext
    intro j r
    rw [show Finsupp.single j r = r • Finsupp.single j (1:k) by simp,map_smul,map_smul]
    congr 1
    simp [lin,inverseUnary]
  have ra : lin (fun i => f [i]) = e.toLinearMap := he
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro j i h
    rw [add_zero]
    have r := hback [j] (by simp) i (by rw [hi]; exact h)
    simpa [degree] using r
  · intro j i h; simp [inverseUnary] at h
  · intro j i h; simp [inverseUnary] at h
  · intro i
    simp [inverseUnary,hm,hn,lin,Finsupp.linearCombination_apply]
  · intro i
    rw [l,← unary_single f i,he]
    simp [inverseUnary,hm,lin]
  · intro i
    rw [ra]
    simp [inverseUnary,hn,lin]

def fromMinimalPath (base : Ops k A) (m : Ops k B)
    (f : List B → Letters k (HomLabel H t t))
    (e : Letters k B ≃ₗ[k] Letters k (HomLabel H t t)) :
    AnchoredArrow k A B H t :=
  ⟨base,m,f,inverseUnary e⟩

theorem fromMinimalPath_valid (base : Ops k A) (m : Ops k B)
    (f : List B → Letters k (HomLabel H t t))
    (e : Letters k B ≃ₗ[k] Letters k (HomLabel H t t)) (he : unary f = e.toLinearMap)
    (hm : ContactDescent.Small.Minimal a m)
    (hn : ContactDescent.Small.Minimal bdeg (atObject H t base))
    (zero : f [] = 0)
    (chain : (expand f).comp (insertionBar a m) =
      (insertionBar bdeg (atObject H t base)).comp (expand f))
    (proj : ∀ i, (project bdeg i).comp (expand f) = (expand f).comp (project a i))
    (backProj : ∀ i, (project a i).comp (expand (backTerms f e he)) =
        (expand (backTerms f e he)).comp (project bdeg i)) :
    (fromMinimalPath base m f e).Valid g a := by
  refine ⟨hm,hn.empty,hn.grade,hn.square,zero,?_,?_,?_⟩
  · intro w j hj
    by_cases h : w = []
    · simp [h,fromMinimalPath,zero] at hj
    · exact word_read_grade f proj w h j hj
  · intro w
    exact LinearMap.congr_fun chain (word w)
  · exact inverseUnary_valid f e he (word_read_grade _ backProj) m _ hm.unary hn.unary

#print axioms inverseUnary_valid
#print axioms fromMinimalPath_valid
end HigherReconstruction.ContactDescent.Small.SelectedCells
end
