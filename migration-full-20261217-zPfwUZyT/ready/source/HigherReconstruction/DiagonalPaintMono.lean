import HigherReconstruction.DiagonalPaintCocycle
import HigherReconstruction.DiagonalGraphMono

noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Paint
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalTower DiagonalDGA PointRecovery.Morita PointRecovery.Morita.Table
open DiagonalWeights
open Prism
universe u v
variable {k : Type u} {A : Type v} [Field k] {g : A → ℤ}
    {D : RawDG k g} {W : Prism.Odd D} {t : k}
    {B : Table.{u,max u v,0} k Bool} {x y z m : Bool}
    {p q n : ℤ}
set_option maxHeartbeats 800000
set_option maxRecDepth 4000

namespace Palette
variable (R : Palette B W t)

open PointRecovery.Morita.Terms (Inputs)
open Table.Walk
variable {U : DiagonalDGA.Algebra.{u,max u v} k} (N : Frame D U)
    (i : Bool) (f : Chain U.c (B.hom i i))
    (h : ∀ p a, R.enc i i p (f.app p a) = N.encode p a)

def colorWord (d : List ℤ) (u : Inputs U.c d) :=
  mono B i d (Terms.move f d u)

include h in
theorem color_path (d : List ℤ) (u : Inputs U.c d) :
    Prism.Mono i (R.path (colorWord (U:=U) i f d u)) ∧
    tensor (R.path (colorWord (U:=U) i f d u)) = N.letters d u := by
  induction d with
  | nil => exact ⟨by simp [colorWord,mono,Prism.Mono],rfl⟩
  | cons l d ih =>
    obtain ⟨he,e⟩ := ih u.2
    rw [colorWord,Terms.move,mono,path_cons,h]
    constructor
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · rfl
      · exact he _ ha
    · rw [colorWord] at e
      rw [tensor_cons,e];rfl

include h in
theorem colorAlong (c : Cycle B 0) :
    Terms.Along f (N.Taylor ((R.cocycle c).atObj i)) (c.output i) := by
  intro d u
  apply R.inj i i (Terms.wt d)
  obtain ⟨he,ht⟩ := R.color_path N i f h d u
  have a := Splice.restrict_ev (R.terms c) i _ he
  rw [ht,R.terms_eval] at a
  rw [h,N.Taylor_encode,Crossing.Two.Cocycle.at_symbol]
  exact a.symm.trans (R.value_at c (colorWord (U:=U) i f d u)
    (n:=Terms.wt d) (by rw [colorWord,mono_degree,add_zero])).symm

#print axioms color_path
#print axioms colorAlong

end Palette
end HigherReconstruction.Characteristic.DiagonalBar.Paint
end
