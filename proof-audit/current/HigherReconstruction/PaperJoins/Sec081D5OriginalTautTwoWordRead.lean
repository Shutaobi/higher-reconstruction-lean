import HigherReconstruction.GKExtended
import HigherReconstruction.D5GeoCompletedChartExtracted
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.RelativeMark22
open Moment Moment.Transfer

universe u v
variable {K Γ E : Type u} [Field K] [Ring Γ] [Ring E]
    [Algebra (Cartan K) Γ] [Algebra (Ambient K) Γ] [Algebra (Ambient K) E]
variable {S W : Type v} [CommRing S] [AddCommGroup W] [Module S W]
variable {b : Weyl.Vec (Cartan K)}

def pathThreeTaut22 (T : Extending.Extended b Γ) : Γ :=
  T.U * T.X .v₁ * T.X .u₁

def pathFiveTaut22 (T : Extending.Extended b Γ) : Γ :=
  T.U * T.X .u₂ * T.X .plus * T.X .qplus * T.X .v₂

/-- The row on the *given* augmentation. The evaluator is applied after i;
it may be the actual affine-chart projection and residue-fibre action. -/
def tautRowRead22 (i : Γ →ₐ[Ambient K] E)
    (ev : E →+* Module.End S W) (ξ : W →ₗ[S] S) (a : Γ) : W →ₗ[S] S :=
  ξ.comp (ev (i a))

def tautMinor22 (f g : W →ₗ[S] S) (u v : W) : S :=
  f u * g v - f v * g u

private theorem tautCramer22 (f g h : W →ₗ[S] S) (u v : W) (s t : S) :
    tautMinor22 f g u v * h (s • u + t • v) =
      tautMinor22 h g u v * f (s • u + t • v) +
      tautMinor22 f h u v * g (s • u + t • v) := by
  have atSum (l : W →ₗ[S] S) : l (s • u + t • v) = s * l u + t * l v := calc
    l (s • u + t • v) = l (s • u) + l (t • v) := l.map_add _ _
    _ = s • l u + t • l v := congrArg₂ (· + ·) (l.map_smul s u) (l.map_smul t v)
    _ = _ := rfl
  rw [atSum h, atSum f, atSum g]
  unfold tautMinor22
  ring

/-- The two actual path frames give a single cross-multiplied return-row
identity, already over the original chart ring. No nonvanishing minor
is assumed. u,v are any independently supplied frame for the physical
e₂ summand, not the putative two generating path rows. -/
theorem originalTautologicalTwoWordReturn22
    (T : Extending.Extended b Γ) (i : Γ →ₐ[Ambient K] E)
    (ev : E →+* Module.End S W) (ξ : W →ₗ[S] S) (u v free : W)
    (frame₂ : ∀ x : W, ev (i (T.E (some (1 : Moment.V)))) x = x →
      ∃ s t : S, x = s • u + t • v) :
    let row := tautRowRead22 i ev ξ
    let p := pathThreeTaut22 T
    let q := pathFiveTaut22 T
    tautMinor22 (row T.U) (row p) u v * row (q * T.Z) free =
      tautMinor22 (row q) (row p) u v * row (-(b 0 + b 1) • T.E none) free +
      tautMinor22 (row T.U) (row q) u v * row (p * T.Z) free := by
  let ρ : Γ →+* Module.End S W := ev.comp i.toRingHom
  let x : W := ρ T.Z free
  let row := tautRowRead22 i ev ξ
  let p := pathThreeTaut22 T
  let q := pathFiveTaut22 T
  change tautMinor22 (row T.U) (row p) u v * row (q * T.Z) free =
    tautMinor22 (row q) (row p) u v * row (-(b 0 + b 1) • T.E none) free +
    tautMinor22 (row T.U) (row q) u v * row (p * T.Z) free
  have hx : ev (i (T.E (some (1 : Moment.V)))) x = x := calc
    _ = ρ (T.E (some 1) * T.Z) free :=
      congrArg (fun e : Module.End S W => e free) (ρ.map_mul _ _).symm
    _ = x := congrArg (fun a : Γ => ρ a free) T.sourceZ
  obtain ⟨s,t,hst⟩ := frame₂ x hx
  have atReturn (a : Γ) : row (a * T.Z) free = row a x :=
    congrArg (fun e : Module.End S W => ξ (e free)) (ρ.map_mul a T.Z)
  rw [← T.extra, atReturn q, atReturn T.U, atReturn p, hst]
  exact tautCramer22 (row T.U) (row p) (row q) u v s t

#print axioms originalTautologicalTwoWordReturn22
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.RelativeMark22
