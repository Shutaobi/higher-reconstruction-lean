import HigherReconstruction.PDAlgebra
import HigherReconstruction.PDSlots
import HigherReconstruction.PDCobar

/-!
# Corner stability and the actual four multiplications

For a∈De, b∈eDe, c∈eD the products ab, b b', bc and ac land
in De, eDe, eD and D respectively. These identities imply all four
coassociative laws on the projected coproducts, including the first
map, dual to De ⊗̂ eD → D.
-/
noncomputable section
namespace HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open scoped TensorProduct
universe u
variable {k : Type u} [Field k] {V W Z : Type u}
  [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
  [AddCommGroup Z] [Module k Z]

variable {X Y T : Type u}
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] [AddCommGroup T] [Module k T]
variable {A : Discrete k V} {B : Discrete k W} {C : Discrete k Z}

variable {D : Discrete k X} {E : Discrete k Y} {L : Discrete k T}

namespace Pointed
variable (D : Pointed A)
abbrev l := Slot.of D.de
abbrev m := Slot.of D.ede
abbrev r := Slot.of D.ed

theorem project_l (x : Dual k V) : D.l.project x = D.mul x D.e := D.right_eq x
theorem project_m (x : Dual k V) : D.m.project x = D.mul (D.mul D.e x) D.e := D.both_eq x
theorem project_r (x : Dual k V) : D.r.project x = D.mul D.e x := D.left_eq x

theorem el (x : D.m.U.E) : D.mul D.e (D.m.lift x) = D.m.lift x := by
  have h := D.m.project_lift x
  rw [D.project_m] at h
  calc
    D.mul D.e (D.m.lift x) =
        D.mul D.e (D.mul (D.mul D.e (D.m.lift x)) D.e) := congrArg (D.mul D.e) h.symm
    _ = D.m.lift x := by
      rw [← D.assoc_mul,← D.assoc_mul,D.ee,h]

theorem er (x : D.m.U.E) : D.mul (D.m.lift x) D.e = D.m.lift x := by
  have h := D.m.project_lift x
  rw [D.project_m] at h
  rw [D.el] at h
  exact h

theorem stable_d : (Slot.all A).Stable D.l D.r D.p :=
  fun _ _ => rfl

theorem stable_l : D.l.Stable D.l D.m D.p := by
  intro x y
  rw [D.project_l]
  change D.mul (D.mul _ _) D.e = D.mul _ _
  rw [D.assoc_mul,D.er]

theorem stable_m : D.m.Stable D.m D.m D.p := by
  intro x y
  rw [D.project_m]
  change D.mul (D.mul D.e (D.mul _ _)) D.e = D.mul _ _
  rw [←D.assoc_mul D.e,D.el,D.assoc_mul,D.er]

theorem stable_r : D.r.Stable D.m D.r D.p := by
  intro x y
  rw [D.project_r]
  change D.mul D.e (D.mul _ _) = D.mul _ _
  rw [←D.assoc_mul,D.el]

def cuts : Pieces.Cuts D.corners.pieces where
  d := (Slot.all A).split D.l D.r D.p
  l := D.l.split D.l D.m D.p
  m := D.m.split D.m D.m D.p
  r := D.r.split D.m D.r D.p
  assocD := (Slot.all A).coassoc D.l D.r D.m D.p D.assoc D.stable_l D.stable_r
  assocL := D.l.coassoc D.l D.m D.m D.p D.assoc D.stable_l D.stable_m
  assocM := D.m.coassoc D.m D.m D.m D.p D.assoc D.stable_m D.stable_m
  assocR := D.r.coassoc D.m D.r D.m D.p D.assoc D.stable_m D.stable_r

theorem prod_d (x : D.l.U.E) (y : D.r.U.E) :
    D.cuts.d.mulTest x y = D.mul (D.l.lift x) (D.r.lift y) :=
  (Slot.all A).stable_mul D.l D.r D.p D.stable_d x y

theorem prod_l (x : D.l.U.E) (y : D.m.U.E) :
    D.l.lift (D.cuts.l.mulTest x y) = D.mul (D.l.lift x) (D.m.lift y) :=
  D.l.stable_mul D.l D.m D.p D.stable_l x y

theorem prod_m (x y : D.m.U.E) :
    D.m.lift (D.cuts.m.mulTest x y) = D.mul (D.m.lift x) (D.m.lift y) :=
  D.m.stable_mul D.m D.m D.p D.stable_m x y

theorem prod_r (x : D.m.U.E) (y : D.r.U.E) :
    D.r.lift (D.cuts.r.mulTest x y) = D.mul (D.m.lift x) (D.r.lift y) :=
  D.r.stable_mul D.m D.r D.p D.stable_r x y

#print axioms cuts
#print axioms prod_d
end Pointed
end HigherReconstruction.PCDual

