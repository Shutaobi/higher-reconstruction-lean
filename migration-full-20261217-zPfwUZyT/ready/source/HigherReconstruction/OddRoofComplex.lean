import HigherReconstruction.OddRoofConjugate
import HigherReconstruction.OddRoofLinear

/-! The two legs and the projection as honest maps of normalized graded
cochains. No dimension count and no assumption about Hochschild cohomology.
Arity zero is present at every stage. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I T : Type*} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 600000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold

def fixedSpace (k T : Type*) [Field k] : Submodule k (Co k (T × ℤ)) :=
  LinearMap.ker (conjugate - LinearMap.id)

theorem mem_fixed {f : Co k (T × ℤ)} : f ∈ fixedSpace k T ↔ Fixed f := by
  rw [fixedSpace,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero,
    conjugate_eq]
  rfl

variable [CharZero k] (P : Palette k I)

theorem even_unit : UnitalZero (dg₀ P) (P.u,0) :=
  ⟨d_grade P _ _ rfl,rfl,fun x => (dg₀_units P x).1,fun x => (dg₀_units P x).2⟩

theorem odd_unit : UnitalZero (dg₁ P) (P.u,0) :=
  ⟨d_grade P _ _ rfl,rfl,fun x => (dg₁_units P x).1,fun x => (dg₁_units P x).2⟩

theorem conjugate_δ (p : ℤ) (f : Co k (P.S × ℤ)) :
    conjugate (δ (dg₁ P) p f) = δ (dg₁ P) p (conjugate f) := by
  rw [δ_eval,δ_eval,dg₁_m,conjugate_differential]

theorem avg_δ (p : ℤ) (f : Co k (P.S × ℤ)) :
    avg (δ (dg₁ P) p f) = δ (dg₁ P) p (avg f) := by
  rw [avg_eval,avg_eval,map_smul,map_add,conjugate_δ]

/-- The original πf|E₀ is a cochain map even on non-invariant inputs.
The right hand side is not defined by transporting the left hand side:
it uses the independent exterior-algebra bar differential. -/
theorem restrict_δ (p : ℤ) (f : Co k (P.S × ℤ)) :
    restrict P (δ (dg₁ P) p f) = δ (dg₀ P) p (restrict P f) := by
  rw [← restrict_avg P (δ _ _ _),avg_δ,← restrict_avg P f,
    δ_eval,δ_eval,dg₁_m,dg₀_m,restrict_differential P (avg_fixed f)]

abbrev evenC (p : ℤ) := nc k (wt false P.g) (P.u,0) p
abbrev oddC (p : ℤ) := nc k (wt true P.g) (P.u,0) p
abbrev plusC (p : ℤ) := oddC P p ⊓ fixedSpace k P.S

abbrev evenD (p : ℤ) : evenC P p →ₗ[k] evenC P (p+1) := normalizedD (even_unit P) p
abbrev oddD (p : ℤ) : oddC P p →ₗ[k] oddC P (p+1) := normalizedD (odd_unit P) p

def plusD (p : ℤ) : plusC P p →ₗ[k] plusC P (p+1) :=
  (δ (dg₁ P) p).restrict (by
    intro f hf
    refine ⟨(odd_unit P).stable hf.1,mem_fixed.mpr ?_⟩
    rw [δ_eval,dg₁_m]
    exact fixed_differential P (mem_fixed.mp hf.2) p)

theorem plus_square (p : ℤ) : (plusD P (p+1)).comp (plusD P p) = 0 := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  exact δ_square (dg₁ P) f.property.1.2

def inclusion (p : ℤ) : plusC P p →ₗ[k] oddC P p := Submodule.inclusion inf_le_left

def reynolds (p : ℤ) : oddC P p →ₗ[k] plusC P p :=
  avg.restrict (by
    intro f hf
    refine ⟨?_,mem_fixed.mpr (avg_fixed f)⟩
    rw [avg_eval]
    exact (oddC P p).smul_mem _ ((oddC P p).add_mem hf
      ⟨conjugate_normal hf.1,conjugate_grade hf.2⟩))

def projection (p : ℤ) : oddC P p →ₗ[k] evenC P p :=
  (restrict P).restrict (fun _ hf => ⟨restrict_normal P hf.1,restrict_any_grade P hf.2⟩)

def literal (p : ℤ) : plusC P p →ₗ[k] evenC P p := (projection P p).comp (inclusion P p)

theorem retract (p : ℤ) : (reynolds P p).comp (inclusion P p) = LinearMap.id := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  exact avg_of_fixed (mem_fixed.mp f.property.2)

theorem factor (p : ℤ) : (literal P p).comp (reynolds P p) = projection P p := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  exact restrict_avg P f.val

theorem inclusion_chain (p : ℤ) :
    (inclusion P (p+1)).comp (plusD P p) = (oddD P p).comp (inclusion P p) := by
  apply LinearMap.ext
  intro f
  rfl

theorem reynolds_chain (p : ℤ) :
    (reynolds P (p+1)).comp (oddD P p) = (plusD P p).comp (reynolds P p) := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  exact avg_δ P p f.val

theorem projection_chain (p : ℤ) :
    (projection P (p+1)).comp (oddD P p) = (evenD P p).comp (projection P p) := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  exact restrict_δ P p f.val

theorem literal_chain (p : ℤ) :
    (literal P (p+1)).comp (plusD P p) = (evenD P p).comp (literal P p) := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  exact restrict_δ P p f.val

theorem literal_coefficient (p : ℤ) (f : plusC P p) (w : List (P.S × ℤ)) (a : P.S × ℤ) :
    (literal P p f).val w a = f.val (w.map twice) (twice a) :=
  restrict_coefficient P (mem_fixed.mp f.property.2) w a

#print axioms even_unit
#print axioms odd_unit
#print axioms restrict_δ
#print axioms plus_square
#print axioms retract
#print axioms factor
#print axioms inclusion_chain
#print axioms reynolds_chain
#print axioms projection_chain
#print axioms literal_chain
#print axioms literal_coefficient
end Taylor
end HigherReconstruction.OddRoof
