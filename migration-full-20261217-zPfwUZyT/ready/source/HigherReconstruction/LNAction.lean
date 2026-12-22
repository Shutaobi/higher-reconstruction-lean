import HigherReconstruction.LNMatrix
/-! Actual insertion on marked paths, with the suspended Koszul parity.
A second marked path is evaluated only on two closed entries; neither
the differential formula nor the composition law is assumed. -/

noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical TensorProduct
universe u v w z
variable {k : Type u} [Field k] {A : Type v} {B : Type w} {N : ℕ}
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 5400

variable {δ ε η : Mat k A N} {m : Ops k A} {g : A → ℤ}

theorem paths_grade (p : IsGrade g (fun _ => 0) (fun _ => 0) 0 δ) (i j : Fin N) :
    paths δ i j ∈ BarTriangular.Homogeneous k g 0 := by
  unfold paths
  refine Submodule.sum_mem _ fun n hn => ?_
  clear hn
  induction n generalizing i with
  | zero =>
    simp only [layer]
    split
    · simpa [degree,word_nil] using word_grade (k:=k) g []
    · exact Submodule.zero_mem _
  | succ n ih =>
    simp only [layer]
    refine Submodule.sum_mem _ fun v _ => ?_
    have h : ∀ a ∈ (δ i v).support, g a = 0 := by simpa using p i v
    simpa only [zero_add] using grade_mul (letter_grade h) (ih v)

theorem paths_even (p : IsGrade g (fun _ => 0) (fun _ => 0) 0 δ) (i j : Fin N) :
    parity g (paths δ i j) = paths δ i j := by
  rw [parity_grade (paths_grade p i j)]
  simp [koszulSign]

theorem splice_action (d : Upper δ) (e : Upper ε)
    (p : IsGrade g (fun _ => 0) (fun _ => 0) 0 δ)
    (m0 : m [] = 0) (u : curved m δ = 0) (v : curved m ε = 0) (x : Mat k A N)
    (i j : Fin N) :
    insertionBar g m (splice δ ε x i j) = splice δ ε (diff m δ ε x) i j := by
  have de := (cycle δ d g m m0).mp u
  have ee := (cycle ε e g m m0).mp v
  refine same_variation (D:=fun i j => insertionBar g m (splice δ ε x i j))
    (triangular ε e) (triangular δ d) ?_ (splice_split d e _) ?_ i j
  · intro a b
    rw [Relative.apply (insertion_odd g m),splice_split d e x a b]
    simp only [map_add,map_sum,TensorProduct.map_tmul,LinearMap.id_apply,paths_even p,
      de,ee,TensorProduct.zero_tmul,TensorProduct.tmul_zero,Finset.sum_const_zero,
      add_zero,zero_add]
  · intro a b
    rw [splice_read d e,← splice_taylor m m0]
    exact LinearMap.congr_fun (BarNormalizedDefect.corestrict_insertion g m) _

theorem splice_closed (d : Upper δ) (e : Upper ε)
    (p : IsGrade g (fun _ => 0) (fun _ => 0) 0 δ)
    (m0 : m [] = 0) (u : curved m δ = 0) (v : curved m ε = 0) {x : Mat k A N}
    (dx : diff m δ ε x = 0) (i j : Fin N) :
    insertionBar g m (splice δ ε x i j) = 0 := by
  rw [splice_action d e p m0 u v,dx]
  simp [splice,sandwich]

theorem twice_action (d : Upper δ) (e : Upper ε) (z : Upper η)
    (p : IsGrade g (fun _ => 0) (fun _ => 0) 0 δ)
    (q : IsGrade g (fun _ => 0) (fun _ => 0) 0 ε)
    (m0 : m [] = 0) (u : curved m δ = 0) (v : curved m ε = 0) (w : curved m η = 0)
    {x y : Mat k A N} (dx : diff m δ ε x = 0) (dy : diff m ε η y = 0)
    (i j : Fin N) :
    insertionBar g m (twice δ ε η x y i j) = splice δ η (comp m δ ε η x y) i j := by
  have de := (cycle δ d g m m0).mp u
  have ze := (cycle η z g m m0).mp w
  have xc := splice_closed d e p m0 u v dx
  have yc := splice_closed e z q m0 v w dy
  refine same_variation (D:=fun i j => insertionBar g m (twice δ ε η x y i j))
    (triangular η z) (triangular δ d) ?_ (splice_split d z _) ?_ i j
  · intro a b
    rw [Relative.apply (insertion_odd g m),twice_split d e z x y a b]
    simp only [map_add,map_sum,TensorProduct.map_tmul,LinearMap.id_apply,paths_even p,
      de,ze,xc,yc,TensorProduct.zero_tmul,TensorProduct.tmul_zero,Finset.sum_const_zero,
      add_zero,zero_add]
  · intro a b
    rw [splice_read d z,← twice_taylor m m0]
    exact LinearMap.congr_fun (BarNormalizedDefect.corestrict_insertion g m) _

#print axioms splice_action
#print axioms twice_action

end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
end
