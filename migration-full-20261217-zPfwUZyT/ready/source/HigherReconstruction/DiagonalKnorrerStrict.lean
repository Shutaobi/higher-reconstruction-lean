import HigherReconstruction.DiagonalKnorrerChain
import HigherReconstruction.DiagonalKnorrerFull
import HigherReconstruction.DiagonalBRTVAdmitMatrix
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
universe z
variable {J : Type z}



namespace Z2
open DiagonalRect LaurentEvaluateOne

namespace Knorrer
open Matrix
open scoped Classical
set_option maxRecDepth 4300
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 160000
variable {A C : Type v} [CommRing A] [CommRing C]
    {s t d : Shape} {f : A} {m r : ℤ}
variable (φ : k →+* A) (ψ : k →+* C) (ρ : A →+* C) (h : ρ.comp φ = ψ)
    (y w : C) {X Y Z : Label f}


def tensorTable (f : A) :=
  (literal ψ (ρ f+y*w)).dg.full (obj ρ y w)

/-- The strict dg functor underlying Knörrer's block construction. -/
def strict (h : ρ.comp φ = ψ) (f : A) :
    (literal φ f).dg.StrictMap (tensorTable ψ ρ y w f) where
  f := chain φ ψ ρ y w h
  one Q := by
    apply Subtype.ext
    change raw ψ (app φ ψ ρ y w h Q Q 0 ((literal φ f).dg.id Q)) =
      raw ψ ((literal ψ (ρ f+y*w)).dg.id (obj ρ y w Q))
    rw [entry,entry_id,entry_id,lift_one]
    exact (double_one Q.down.size).symm
  mul := by
    intro X Y Z n m r e x z
    apply Subtype.ext
    change raw ψ (app φ ψ ρ y w h X Z r ((literal φ f).dg.m e x z)) =
      raw ψ ((literal ψ (ρ f+y*w)).dg.m e (app φ ψ ρ y w h Y Z n x)
        (app φ ψ ρ y w h X Y m z))
    rw [entry,entry_mul,entry_mul,entry,entry,lift_mul ρ e]

theorem shifted (f : A) : (literal φ f).dg.Shifts := by
  intro Q n
  obtain ⟨X,rfl⟩ := entry_onto φ Q
  obtain ⟨Y,h⟩ := Slice.all_shifts (AddMonoidAlgebra.single 1 f) φ X n
  exact ⟨(entryMap φ f).obj Y, ((entryMap φ f).arrow.shift X Y n).mp h⟩

#print axioms strict
#print axioms shifted

end Knorrer
end Z2
end HigherReconstruction.PointRecovery.Morita
end
