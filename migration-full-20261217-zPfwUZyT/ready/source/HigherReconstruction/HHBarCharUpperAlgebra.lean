import HigherReconstruction.HHBarCharUpperDifferential

noncomputable section
namespace HigherReconstruction
open DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalRect DiagonalEnriched
universe u v
variable {A : Type u} [CommRing A] {p : Periodic A}
  {U V W Z : Probe A p} {i j n q t l : ℤ}
set_option maxHeartbeats 480000

namespace Characteristic.Upper

theorem tridecomp (x y : T U V n) (i : ℤ) :
    (x + twist i y).1 = x.1 + twist i y.1 ∧
    (x + twist i y).2.1 = x.2.1 + twist i y.2.1 ∧
    ∀ v : U.space, (x + twist i y).2.2.val v =
      x.2.2.val v + twist i (y.2.2.val v) := by
  unfold twist
  split <;> exact ⟨rfl,rfl,fun _ => rfl⟩

variable {f : Ar U V 0} (hf : (H U V).d 0 f=0)

theorem off_rule (e : i+j=n) (x : T U V i) (y : T U V j) (v : U.space) :
    ((matrix hf).d n (prod e x y)).2.2.val v =
    (prod (show i+1+j=n+1 by omega) ((matrix hf).d i x) y).2.2.val v +
    twist i ((prod (show i+(j+1)=n+1 by omega) x ((matrix hf).d j y)).2.2.val v) := by
  subst n
  have one (x : V.space) : twist 1 x= -x := rfl
  simp only [block_d,block,ff,ss,ff_d,ss_d,minus_sign,one,twist_sum,
    map_add,map_sub,map_neg,twist_map]
  unfold twist
  split <;> split <;> abel

theorem rule (e : i+j=n) (x : T U V i) (y : T U V j) :
    (matrix hf).d n (prod e x y) =
    prod (show i+1+j=n+1 by omega) ((matrix hf).d i x) y +
    twist i (prod (show i+(j+1)=n+1 by omega) x ((matrix hf).d j y)) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [(tridecomp _ _ _).1]
    exact op_d e x.1 y.1
  · rw [(tridecomp _ _ _).2.1]
    exact op_d e x.2.1 y.2.1
  · apply Subtype.ext
    apply LinearMap.ext
    intro v
    rw [(tridecomp _ _ _).2.2]
    exact off_rule hf e x y v

def triangular : DiagonalDGA.Algebra.{u,u} A where
  c := matrix hf
  u := unit U V
  m := prod
  du := unit_d hf
  unit := unital
  assoc := assoc
  leibniz := rule hf

#print axioms off_rule
#print axioms triangular


end Characteristic.Upper
end HigherReconstruction
