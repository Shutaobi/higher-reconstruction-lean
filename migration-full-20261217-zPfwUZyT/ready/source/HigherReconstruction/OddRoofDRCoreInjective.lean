import HigherReconstruction.OddRoofDRCollectBlocks

/-! The actual singleton-to-array projection is injective. A word/output
coordinate can occur in only one homogeneous shifted summand. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.Characteristic.Unfold (wt)
open HigherReconstruction.BarTriangular (degree)
open scoped TensorProduct DirectSum Classical
set_option maxHeartbeats 460000
set_option synthInstance.maxHeartbeats 125000

variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] (P : Palette k I) (W : ℕ)
private abbrev coreDegree (p : ℤ) := ↥(tail P .even (W:ℤ) 1 (p+1))
local notation "G₀" => coreDegree P W

def coefficientDegree (w : List (E P)) (a : E P) : ℤ :=
  wt false P.g a - degree (wt false P.g) w - 1

def arrayCoefficient (w : List (E P)) (a : E P) : Arrays P →ₗ[k] k :=
  (Finsupp.lapply a : (E P →₀ k) →ₗ[k] k).comp (LinearMap.proj w)

theorem coefficient_off_grade (w : List (E P)) (a : E P) {p : ℤ}
    (x : G₀ p) (h : p ≠ coefficientDegree P w a) : x.val w a = 0 := by
  by_contra h0
  have hdegree : wt false P.g a = degree (wt false P.g) w + (p+1) :=
    tail_grade P x.property w a (Finsupp.mem_support_iff.mpr h0)
  apply h
  unfold coefficientDegree
  omega

theorem coefficient_comp_strip (w : List (E P)) (a : E P) :
    (arrayCoefficient P w a).comp (strip (P:=P) (W:=W)) =
      (arrayCoefficient P w a).comp
        ((Submodule.subtype (tail P .even (W:ℤ) 1 (coefficientDegree P w a+1))).comp
          (DirectSum.component k ℤ G₀ (coefficientDegree P w a))) := by
  apply DirectSum.linearMap_ext
  intro p
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply]
  rw [strip,DirectSum.toModule_lof]
  by_cases h : p=coefficientDegree P w a
  · subst p
    rw [DirectSum.component.lof_self]
  · simp only [DirectSum.component.of,dif_neg h,map_zero]
    exact coefficient_off_grade P W w a x h

theorem coefficient_strip_read (w : List (E P)) (a : E P) (z : Out P W) :
    strip z w a = (DirectSum.component k ℤ G₀ (coefficientDegree P w a) z).val w a :=
  LinearMap.congr_fun (coefficient_comp_strip P W w a) z

theorem strip_injective : Function.Injective (strip (P:=P) (W:=W)) := by
  intro x y h
  apply DirectSum.ext_component k
  intro p
  apply Subtype.ext
  funext w
  apply Finsupp.ext
  intro a
  by_cases hp : p=coefficientDegree P w a
  · subst p
    exact (coefficient_strip_read P W w a x).symm.trans
      ((congrArg (arrayCoefficient P w a) h).trans (coefficient_strip_read P W w a y))
  · exact (coefficient_off_grade P W w a _ hp).trans (coefficient_off_grade P W w a _ hp).symm

theorem core_injective : Function.Injective (core (P:=P) (W:=W)) :=
  (strip_injective P W).comp (PiTensorProduct.subsingletonEquiv (0:Fin 1)).injective

#print axioms coefficient_off_grade
#print axioms coefficient_comp_strip
#print axioms strip_injective
#print axioms core_injective
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector

