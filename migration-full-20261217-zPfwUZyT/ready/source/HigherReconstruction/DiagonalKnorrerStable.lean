import HigherReconstruction.DiagonalKnorrerStrict
import HigherReconstruction.DiagonalBRTVIdentity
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


/-- Precisely the H⁰-level assertion for this tensor functor. The
inverse image condition uses only stable (homotopy) isomorphism; no
lift of stable maps, strict diagonalization or higher-Hom statement
is supplied. -/
structure Stable (h : ρ.comp φ = ψ) (f : A) : Prop where
  full : (strict φ ψ ρ y w h f).FullyFaithful
  dense : ∀ Q : Label (ρ f+y*w), ∃ (P : Label f)
    (a : (literal ψ _).dg.Hom (obj ρ y w P) Q 0), (literal ψ _).dg.Invertible a

variable {φ ψ ρ y w h}

def Stable.equivalence (s : Stable φ ψ ρ y w h f) :
    QuasiEquivalence (literal φ f) (literal ψ (ρ f+y*w)) where
  obj := obj ρ y w
  arrow := (strict φ ψ ρ y w h f).promote s.full (shifted φ f)
  dense Q := by
    obtain ⟨P,a,e⟩ := s.dense Q
    exact ⟨P,e.matching⟩

def Stable.route (s : Stable φ ψ ρ y w h f) :
    Route (literal φ f) (literal ψ (ρ f+y*w)) := .forward s.equivalence

theorem Stable.forwarding (s : Stable φ ψ ρ y w h f) (X Y : Label f) (n : ℤ)
    (a : ((literal φ f).dg.hom X Y).X n) :
    raw ψ (q:=obj ρ y w X) (r:=obj ρ y w Y) (n:=n)
      ((s.equivalence.arrow.f X Y).app n a) = lift ρ n (raw φ a) := rfl

theorem Stable.quasi (s : Stable φ ψ ρ y w h f) (X Y : Label f) :
    Quasi (chain φ ψ ρ y w h X Y) :=
  s.equivalence.arrow.quasi X Y

#print axioms Stable.equivalence
#print axioms Stable.forwarding
#print axioms Stable.quasi

end Knorrer
end Z2
end HigherReconstruction.PointRecovery.Morita
end
