import HigherReconstruction.DiagonalKnorrerDifferential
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


def obj (Q : Label f) : Label (ρ f+y*w) := ⟨tensor ρ y w Q.down⟩

/-- Matrix entries of homogeneous maps are constrained by parity only.
The coefficient scalar is restricted along φ on the source, ψ on the target. -/
def app (e : ρ.comp φ = ψ) (X Y : Label f) (n : ℤ) :
    ((literal φ f).dg.hom X Y).X n →ₗ[k]
      ((literal ψ (ρ f+y*w)).dg.hom (obj ρ y w X) (obj ρ y w Y)).X n where
  toFun x := ⟨lift ρ n (raw φ x),lift_grade ρ _ x.property⟩
  map_add' x z := Subtype.ext (lift_add ρ n (raw φ x) (raw φ z))
  map_smul' a x := by
    apply Subtype.ext
    change lift ρ n (φ a • raw φ x) = ψ a • lift ρ n (raw φ x)
    rw [lift_scale,show ρ (φ a) = ψ a from DFunLike.congr_fun e a]

theorem entry (x : ((literal φ f).dg.hom X Y).X n) :
    raw ψ (app φ ψ ρ y w h X Y n x) = lift ρ n (raw φ x) := rfl

def chain (h : ρ.comp φ = ψ) (X Y : Label f) :
    Chain ((literal φ f).dg.hom X Y)
      ((literal ψ (ρ f+y*w)).dg.hom (obj ρ y w X) (obj ρ y w Y)) where
  app := app φ ψ ρ y w h X Y
  comm n x := by
    apply Subtype.ext
    change raw ψ (((literal ψ (ρ f+y*w)).dg.hom (obj ρ y w X) (obj ρ y w Y)).d n
        (app φ ψ ρ y w h X Y n x)) = raw ψ (app φ ψ ρ y w h X Y (n+1)
          (((literal φ f).dg.hom X Y).d n x))
    rw [entry_d,entry,entry,entry_d]
    exact (lift_d ρ y w n Y.down.D X.down.D (raw φ x)).symm

#print axioms app
#print axioms chain

end Knorrer
end Z2
end HigherReconstruction.PointRecovery.Morita
end
