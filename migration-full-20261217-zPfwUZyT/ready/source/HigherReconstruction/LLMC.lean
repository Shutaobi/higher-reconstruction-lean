import HigherReconstruction.LLRead
import HigherReconstruction.LLDetect
/-! An all-arity Taylor functor sends each *actual* strictly triangular
Maurer–Cartan matrix to one on the target. We use its literal finite
path sum. No composition, quasi-equivalence or cone assumption enters. -/

noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical TensorProduct
universe u v w z
variable {k : Type u} [Field k] {A : Type v} {B : Type w} {N : ℕ}
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 5400

variable (δ : Mat k A N)

theorem expansion (h : Upper δ) (F : List A → Letters k B) (i j : Fin N) :
    expand F (paths δ i j) = paths (image F δ) i j := by
  have tri : Triangular (fun i j => expand F (paths δ i j)) := by
    refine ⟨fun a b he => by rw [lower δ h _ _ he,map_zero],?_⟩
    intro a
    rw [diag δ h,← word_nil,expand_empty]
  refine same_paths tri (triangular _ (image_upper δ F h)) (transformed δ h F)
    (matrix_split _ (image_upper δ F h)) ?_ i j
  intro a b
  rw [first _ (image_upper δ F h)]
  exact LinearMap.congr_fun (corestrict_expand F) (paths δ a b)

theorem cycle (h : Upper δ) (g : A → ℤ) (m : Ops k A) (m0 : m [] = 0) :
    curved m δ = 0 ↔ ∀ i j, insertionBar g m (paths δ i j) = 0 := by
  have read (i j : Fin N) :
      corestrict (insertionBar g m (paths δ i j)) = curved m δ i j := by
    rw [← image_eq δ m m0]
    exact LinearMap.congr_fun (BarNormalizedDefect.corestrict_insertion g m) (paths δ i j)
  constructor
  · intro mc
    have tri : Triangular (fun i j => parity g (paths δ i j)) := by
      refine ⟨fun i j l => by rw [lower δ h i j l,map_zero],?_⟩
      intro i
      rw [diag δ h,parity_one]
    refine detected (D:=fun i j => insertionBar g m (paths δ i j))
      (triangular δ h) tri ?_ ?_ ?_
    · intro i j
      rw [Relative.apply (insertion_odd g m),matrix_split δ h i j]
      simp only [map_sum,TensorProduct.map_tmul,LinearMap.id_apply]
    · intro i j lt
      simp only [lower δ h _ _ lt,map_zero]
    · intro i j
      rw [read,mc]
      rfl
  · intro c
    funext i j
    rw [← read,c i j,map_zero]
    rfl

theorem lift_mc (h : Upper δ) {g : A → ℤ} {g' : B → ℤ}
    {m : Ops k A} {m' : Ops k B} {F : List A → Letters k B}
    (c : CoalChain g g' m m' F) (m0 : m [] = 0) (m0' : m' [] = 0)
    (mc : curved m δ = 0) : curved m' (image F δ) = 0 := by
  have commit : (expand F).comp (insertionBar g m) =
      (insertionBar g' m').comp (expand F) := HHBarMap.ext_word c
  apply (cycle _ (image_upper δ F h) g' m' m0').mpr
  intro i j
  have chk := LinearMap.congr_fun commit (paths δ i j)
  rw [LinearMap.comp_apply,LinearMap.comp_apply,expansion δ h,
    (cycle δ h g m m0).mp mc i j,map_zero] at chk
  exact chk.symm

#print axioms expansion
#print axioms lift_mc

end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
end
