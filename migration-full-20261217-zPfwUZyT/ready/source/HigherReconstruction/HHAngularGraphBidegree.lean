import HigherReconstruction.HHAngularGraphGround
import HigherReconstruction.HHAngularGraphPureTail
import HigherReconstruction.HHAngularTargetWords
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
universe z
variable {K : Type z} {k I : Type} [Field K] [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b m : ℕ}
namespace Angle
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold

/-! Two actual degrees, neither reduced mod 2. The ordinary edge carries
∂u, not u∂u: the extra u on an η vertex is in the targetable
coefficient. Thus aerial arrows hitting that u are counted too. -/

abbrev Pair := ℤ × ℤ

structure Hom (x : Exterior k I) (d : Pair) : Prop where
  int : x ∈ piece k I d.1
  ext : x ∈ part k I d.2

namespace Hom

variable {x y : Exterior k I} {p q : Pair}

theorem unit : Hom (1 : Exterior k I) 0 := ⟨piece_one,of_layer Graph.layer_one⟩

theorem mul (a : Hom x p) (b : Hom y q) : Hom (x*y) (p+q) :=
  ⟨piece_mul a.int b.int,part_product a.ext b.ext⟩

theorem scale (a : Hom x p) (z : k) : Hom (z • x) p :=
  ⟨Submodule.smul_mem _ _ a.int,Submodule.smul_mem _ _ a.ext⟩

theorem translate (a : Hom x p) (j : ℤ) :
    Hom (period k j • x) ((2*j,0) + p) := by
  have h : Hom (algebraMap (Periodic k) (Exterior k I) (period k j)) (2*j,0) := by
    refine ⟨period_grade _,?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    exact part_over _ (of_layer Graph.layer_one)
  rw [Algebra.smul_def]
  exact h.mul a

theorem gen (l : List I) :
    Hom (Unary.wedge k l) ((l.length:ℤ),(l.length:ℤ)) :=
  ⟨wedge_degree _,of_layer (Graph.layer_gen l)⟩

variable (P : Palette k I)

theorem basic (z : E P) :
    Hom (P.basic z) (Taylor.internal P false z,Taylor.exterior P z) := by
  refine ⟨P.evenFrame.degree z,?_⟩
  change P.basic z ∈ part k I (P.size z.1:ℤ)
  rw [P.basic_eq,part_nat]
  exact P.even_order z

theorem coord (a : Hom x p) (z : E P) (hz : z ∈ (P.basic.repr x).support) :
    (Taylor.internal P false z,Taylor.exterior P z) = p :=
  Prod.ext (P.evenFrame.support a.int z hz) (CF.Array.coord_exterior P a.ext z hz)

theorem act (a : Hom x p) (c : Option I) :
    Hom (op P c x) (p + (periodFlag c-1,periodFlag c-1)) := by
  refine ⟨op_grade P c a.int,?_⟩
  have r := P.basic.linearCombination_repr x
  rw [Finsupp.linearCombination_apply,Finsupp.sum] at r
  rw [← r,map_sum]
  apply Submodule.sum_mem
  intro z hz
  rw [map_smul]
  apply Submodule.smul_mem
  have r := op_exterior P c z
  rw [CF.Array.coord_exterior P a.ext z hz,add_sub_assoc] at r
  exact r

end Hom

def Label.shift : Label I → Pair
  | .exterior _ => (-1,-1)
  | .ordinary => (-2,0)
  | .logarithmic => (0,0)

variable (P : Palette k I)

theorem Hom.hit {x : Exterior k I} {p : Pair} (h : Hom x p) (l : Label I) :
    Hom ((l.hit k).act P x) (p + l.shift) := by
  cases l with
  | exterior i =>
    change Hom (Graph.diff k i x) (p + (-1,-1))
    rw [← theta_op]
    simpa only [periodFlag,zero_sub] using Hom.act P h (some i)
  | logarithmic =>
    change Hom (euler P x) (p + (0,0))
    simpa only [periodFlag,sub_self,Euler_op] using Hom.act P h none
  | ordinary =>
    have r := (Hom.act P h none).translate (-1)
    rw [Euler_op,periodFlag,sub_self,show ((2*(-1),0):Pair) + (p+(0,0)) = p + (-2,0) by
      ext <;> simp; omega] at r
    rw [Label.hit,Hit.act,pow_one,du_apply]
    exact r

theorem Hom.incoming {x : Exterior k I} {p : Pair} (h : Hom x p)
    (a : Slot b m → Label I) (l : List (Slot b m)) :
    Hom (Laurent.incoming P x (l.map (fun e => (a e).hit k)))
      (p + (l.map (fun e => (a e).shift)).sum) := by
  induction l generalizing x p with
  | nil => rw [List.map_nil,List.map_nil,List.sum_nil,add_zero];exact h
  | cons e l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,← add_assoc]
    exact ih (Hom.hit P h (a e))

#print axioms Hom.translate
#print axioms Hom.gen
#print axioms Hom.coord
#print axioms Hom.act
#print axioms Hom.hit
#print axioms Hom.incoming

end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
