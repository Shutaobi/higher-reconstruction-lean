
import HigherReconstruction.MoserCyclicFixed
import HigherReconstruction.MoserCyclicProduct
noncomputable section
namespace HigherReconstruction.Moser.CyclicComplete
open InverseLimit PCTensor Topology
open scoped Classical BigOperators
universe u
variable {k X : Type u} [Field k] [DecidableEq X] (w : X → ℕ)

def diff (i : X) : Words (k:=k) w →ₗ[k] Words (k:=k) w where
  toFun x := ⟨dCyc w i x.val,dCyc_graded i x.property⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add (deriv k i) _ _)
  map_smul' c _ := Subtype.ext (funext fun _ => map_smul (deriv k i) c _)

theorem diff_kills (i : X) : boundary (k:=k) w ≤ LinearMap.ker (diff w i) := by
  intro x hx
  apply LinearMap.mem_ker.mpr
  apply Subtype.ext
  funext n
  exact LinearMap.mem_ker.mp (deriv_kills_comm i
    ((Submodule.Quotient.mk_eq_zero _).mp ((mem_boundary w x).mp hx (n + w i))))

def completedDerivative (i : X) : (Words (k:=k) w ⧸ boundary (k:=k) w) →ₗ[k] Words (k:=k) w :=
  (boundary (k:=k) w).liftQ (R₂:=k) (M₂:=Words (k:=k) w) (τ₁₂:=RingHom.id k)
    (diff w i) (diff_kills w i)

theorem completedDerivative_continuous (i : X) :
    @Continuous _ _ (quotientTopology (k:=k) w) (wordsTopology (k:=k) w) (completedDerivative w i) := by
  letI : TopologicalSpace (Words (k:=k) w) := wordsTopology w
  letI : TopologicalSpace (Words (k:=k) w ⧸ boundary w) := quotientTopology w
  apply (mkQ_quotient (k:=k) w).continuous_iff.mpr
  exact point_factor _ _ _ fun n => ⟨n+w i,deriv k i,fun _ => rfl⟩

variable [Fintype X] [CharZero k]

def eulerCompleted (x : Words (k:=k) w) : Words (k:=k) w :=
  ⟨∑ i, arrowTimes w i (eulerCoeff w x.val i),
    sum_graded (fun i => coeff_graded i x.property)⟩

theorem euler_completed_class (x : Words (k:=k) w) (h0 : trace k X (x.val 0) = 0) :
    (boundary w).mkQ x = (boundary w).mkQ (eulerCompleted w x) := by
  apply (quotientToPieces w).injective
  funext n
  apply embedNeck_inj w n
  change trace k X (x.val n) = trace k X ((eulerCompleted w x).val n)
  exact euler_formula x.property h0 n

#print axioms completedDerivative_continuous
#print axioms euler_completed_class
end HigherReconstruction.Moser.CyclicComplete

