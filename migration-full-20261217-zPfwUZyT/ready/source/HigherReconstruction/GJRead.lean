import HigherReconstruction.GJPaths
import HigherReconstruction.GJTimes

/-!
# Identifying weight-zero cycles with the completed word algebra
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.Moser
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree sumCuts_add sumCuts_mul_left sumCuts_mul_right)
open scoped TensorProduct Classical
universe u
variable {k J : Type u} [Field k]

variable [Fintype J] {W : Series k J} (G : Gamma (bouquet J) W)

theorem realize_mem (f : List J → k) : realize f ∈ G.gr.C 0 := by
  apply (G.degree _ _).mpr
  intro p hp
  exact read_out _ _ _ (by
    rintro ⟨w,hw⟩
    apply hp
    have h : wtG p.arrows = 0 := hw ▸ wt_orig w
    change -(wtG p.arrows:ℤ) = 0
    rw [h];rfl)

theorem mem_iff (x : PathArray k J) :
    x ∈ G.gr.C 0 ↔ ∀ p : Y J, wtG p.arrows ≠ 0 → x p = 0 := by
  rw [G.degree]
  exact forall_congr' (fun p => by
    change (-((wtG p.arrows):ℤ) ≠ 0 → x p = 0) ↔ _
    simp)

theorem coeff_inj {x y : PathArray k J} (hx : x ∈ G.gr.C 0) (hy : y ∈ G.gr.C 0)
    (he : coeff k J x = coeff k J y) : x = y := by
  funext p
  by_cases h : wtG p.arrows = 0
  · obtain ⟨w,rfl⟩ := point_zero h
    exact congrFun he w
  · exact ((mem_iff G _).mp hx _ h).trans ((mem_iff G _).mp hy _ h).symm

theorem closed {x : PathArray k J} (hx : x ∈ G.gr.C 0) : G.gr.d x = 0 :=
  G.ambient.negative (by decide) (G.gr.shift hx)

def series (k J : Type u) [Field k] [Fintype J] : PathArray k J →ₗ[k] Series k J :=
  (pack k J).comp (coeff k J)

theorem series_valid (x : PathArray k J) : Valid (series k J x) := packed _

theorem read_series (x : PathArray k J) : readList k J (series k J x) = coeff k J x :=
  read_pack _

theorem series_realize {P : Series k J} (hp : Valid P) :
    series k J (realize (readList k J P)) = P := by
  rw [series,LinearMap.comp_apply,coeff_realize,pack_read hp]

theorem series_inj {x y : PathArray k J} (hx : x ∈ G.gr.C 0) (hy : y ∈ G.gr.C 0)
    (he : series k J x = series k J y) : x = y :=
  coeff_inj G hx hy (by rw [← read_series x,← read_series y,he])

omit [Fintype J] in
theorem original_full (x : PathArray k J) (v : Vtx.{u}) (w : List J) :
    full (graph J) x v (w.map original) = coeff k J x w := by
  cases v
  rw [full,dif_pos (bouquet_composable _ _)]
  rfl

theorem read_product (x y : PathArray k J) (w : List J) :
    coeff k J (G.ambient.mul x y) w =
      sumCuts (fun l t => coeff k J x l * coeff k J y t) w := by
  rw [G.product]
  change HigherReconstruction.CompletedPathProduct.mul (graph J) _ _
    (PUnit.unit) (w.map original) = _
  rw [HigherReconstruction.CompletedPathProduct.mul,map_cuts]
  exact sumCuts_congr _ (fun _ _ _ => by rw [original_full,original_full])

theorem series_product (x y : PathArray k J) :
    series k J (G.ambient.mul x y) = times (series k J x) (series k J y) := by
  apply eq_of_read (series_valid _) ((series_valid _).times (series_valid _))
  funext w
  rw [read_series,read_product,convolution_value (series_valid _) (series_valid _),
    read_series,read_series]

#print axioms series_inj
#print axioms closed
#print axioms series_product
end HigherReconstruction.PCDual.GZ.Jacobi
