import HigherReconstruction.LBChosen

/-! At a repeated vertex only the actual two strictly unital LH arrows,
their common cycle-coordinate implementation, grading and chain equations
are required. Frame equality and equality of higher coefficients are not. -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Anchor
open BarTriangular BarCoderivation BarVariation HHBarMap COS
open ContactDescent.Small ContactDescent.Small.SelectedCells
universe u
set_option maxHeartbeats 640000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 4200
variable {k : Type u} [Field k] {X Y : Live k}
  {F : ∀ X : Live k, Frame X} {p : Zigzag X.val Y.val}
variable {Q R : Frame X} {U V : Frame Y}

open HHBarMap.DGSide
namespace Local
structure Port (Q R : Frame X) where
  A : Type u
  e : Letters k A ≃ₗ[k] X.val.T
  u : A
  unit : e (Finsupp.single u 1) = 1
  w : A → ℤ
  d : Module.End k (Words k A)
  s : ∀ n : ℤ, COS.H X.val n →ₗ[k] Cy X n
  mark : ∀ n x, (At.boundaries X.val.W X.val.d n).mkQ (s n x) = x
  up : List Q.I → Letters k A
  down : List A → Letters k R.I
  su : Strict Q.unit u up
  sd : Strict u R.unit down
  gu : Graded Q.wt w up
  gd : Graded w R.wt down
  bu : (expand up).comp Q.d = d.comp (expand up)
  bd : (expand down).comp d = R.d.comp (expand down)
  read_up : ∀ a, up [a] = incl e (lift s Q (Finsupp.single a 1))
  read_down : ∀ n (z : Cy X n), unary down (e.symm z.val) =
      R.mark.symm (DFinsupp.single n ((At.boundaries X.val.W X.val.d n).mkQ z))

namespace Port
variable (A : Port Q R)
theorem lift_read : (incl A.e).comp (lift A.s Q) = unary A.up := by
  apply Finsupp.lhom_ext
  intro a r
  rw [show Finsupp.single a r = r • Finsupp.single a (1:k) by simp,
    map_smul,map_smul,LinearMap.comp_apply,unary_single,A.read_up]

def move : Typed Q R (.nil X.val) :=
  local_compare A.u A.w A.d A.up A.down A.su A.sd A.gu A.gd A.bu A.bd
    (Total X) (incl A.e) (quotient X) (lift A.s Q)
    A.lift_read (lift_class A.s Q A.mark) (on_inputs A.e A.down A.read_down)

theorem first (a : Q.I) :
    A.move.f [a] = R.mark.symm (Q.mark (Finsupp.single a 1)) := by
  rw [← unary_single A.move.f a,A.move.first,trivial_frame]
  rfl
end Port

def between (T : Transfers F (X:=X) (Y:=Y) p)
    (a : Port Q (F X)) (b : Port (F Y) U) : Typed Q U p :=
  rebase T a.move b.move

theorem named_column (T : Transfers F (X:=X) (Y:=Y) p)
    (a : Port Q (F X)) (b : Port (F Y) U) (j : Q.I) (n : ℤ) :
    U.mark ((between T a b).f [j]) n = p.equiv n (Q.mark (Finsupp.single j 1) n) := by
  rw [← unary_single (between T a b).f j,(between T a b).first]
  change U.mark (U.mark.symm
    (DFinsupp.mapRange.linearEquiv p.equiv (Q.mark (Finsupp.single j 1)))) n = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

#print axioms Port
#print axioms Port.lift_read
#print axioms Port.move
#print axioms Port.first
#print axioms between
#print axioms named_column
end Local
end HigherReconstruction.HHPrimitive.Anchor
end
