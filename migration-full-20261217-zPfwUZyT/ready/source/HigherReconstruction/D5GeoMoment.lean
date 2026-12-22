import HigherReconstruction.D5GeoArrows
import HigherReconstruction.D5GeoLevels
import HigherReconstruction.D5GeoFunctorial
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# The actual complete moment quotient of the doubled D₅ graph

The closure is an intersection of finite-jet preimages. Thus no
algebraic finite-path relation is silently substituted for closure.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

variable {R : Type*} [CommRing R]
open Edge

def term (a : Edge) : Paths R :=
  arrow a * arrow (rev a) - arrow (rev a) * arrow a

def μ : Paths R := term u₁ + term u₂ + term Edge.plus + term Edge.minus

def diag (b : Weyl.Vec R) : Paths R :=
  b 0 • e 0 + b 1 • e 1 + b 2 • e 2 + b 3 • e 3 + b 4 • e 4

def defect (b : Weyl.Vec R) : Paths R := μ - diag (Weyl.momentE b)

def rel (b : Weyl.Vec R) : Ideal (Paths R) :=
  (TwoSidedIdeal.span ({defect b} : Set (Paths R))).asIdeal

instance (b : Weyl.Vec R) : (rel b).IsTwoSided := by unfold rel;infer_instance

theorem mem_rel (b : Weyl.Vec R) : defect b ∈ rel b :=
  TwoSidedIdeal.subset_span (Set.mem_singleton _)

variable (I : Ideal R) (b : Weyl.Vec R)

def jet (n : ℕ) : Ideal (Paths R) := rel b ⊔ level I n

instance (n : ℕ) : (jet I b n).IsTwoSided where
  mul_mem_of_left := by
    intro x y h
    obtain ⟨a,ha,c,hc,rfl⟩ := Submodule.mem_sup.mp h
    rw [add_mul]
    exact Submodule.mem_sup.mpr ⟨_,(rel b).mul_mem_right y ha,_,(level I n).mul_mem_right y hc,rfl⟩

def closed : Ideal (Paths R) := ⨅ n, jet I b n

instance : (closed I b).IsTwoSided := by unfold closed; infer_instance

theorem mem_closed (x : Paths R) : x ∈ closed I b ↔
    ∀ n, ∃ a ∈ rel b, x - a ∈ level I n := by
  rw [closed,Submodule.mem_iInf]
  refine forall_congr' fun n => ?_
  constructor
  · intro h
    obtain ⟨a,ha,c,hc,rfl⟩ := Submodule.mem_sup.mp h
    exact ⟨a,ha,by simpa using hc⟩
  · rintro ⟨a,ha,h⟩
    exact Submodule.mem_sup.mpr ⟨a,ha,_,h,add_sub_cancel _ _⟩

theorem le_closed : rel b ≤ closed I b := le_iInf fun _ => le_sup_left

abbrev A := Paths R ⧸ closed I b

def π : Paths R →ₐ[R] A I b := Ideal.Quotient.mkₐ R _

theorem surj : Function.Surjective (π I b) := Ideal.Quotient.mk_surjective

theorem vanish (x : Paths R) : π I b x = 0 ↔ x ∈ closed I b :=
  Ideal.Quotient.eq_zero_iff_mem

theorem equation : π I b μ = π I b (diag (Weyl.momentE b)) := by
  rw [← sub_eq_zero,← map_sub,vanish]
  exact le_closed I b (mem_rel b)


end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
