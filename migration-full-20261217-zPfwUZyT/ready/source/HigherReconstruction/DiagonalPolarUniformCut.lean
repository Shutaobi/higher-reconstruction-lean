import HigherReconstruction.DiagonalPolarUniform
import HigherReconstruction.DiagonalPolarSupport

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar
open PointRecovery.Morita PointRecovery.Morita.Hoch
open Axis.MatrixBar.FirstJet
namespace Split
universe u w w' ρ
variable {k : Type u} [Field k] [CharZero k]
    {I I' : Type u} {J : Type w} {J' : Type w'}
    [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
    [Fintype J] [Fintype J'] (A : Split k I J) (B : Split k I' J')
set_option maxRecDepth 4500
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 160000

variable {O O' : Type (u+1)}
  {L : Periodic.Cat.{u} O} {L' : Periodic.Cat.{u} O'}
  [Periodic.Cat.Enriched k L] [Periodic.Cat.Enriched k L']
  (s : A.o.isSome = true ∨ B.o.isSome = true → ∃ a : k, a*a = -1)
  (Z : Periodic.Cat.DG k L) (Z' : Periodic.Cat.DG k L') (K : O) (K' : O')
  (sourceMF : Route A.normalized.chart.geometry (Z.full (L.thickOf K)).world.enhancement)
  (targetMF : Route B.normalized.chart.geometry (Z'.full (L'.thickOf K')).world.enhancement)


variable (H : Hoch.Uniform.{u,u} k)
include s sourceMF targetMF H

theorem recover_uniform_cut
    (p : Periodic.Cat.Path (Z.full (L.thickOf K)).world (Z'.full (L'.thickOf K')).world) :
    A.normalized.Recovered B.normalized :=
  A.recover_uniform B s H ((sourceMF.trans p.route).trans targetMF.symm)

variable {R₀ R₁ : Type u} [CommRing R₀] [CommRing R₁]
    [_root_.Algebra k R₀] [_root_.Algebra k R₁]
    [IsNoetherianRing R₀] [IsNoetherianRing R₁]
    [IsLocalRing R₀] [IsLocalRing R₁]
    [FiniteDimensional k (R₀ ⧸ IsLocalRing.maximalIdeal R₀)]
    [FiniteDimensional k (R₁ ⧸ IsLocalRing.maximalIdeal R₁)]
    {η : Periodic.Cat.Rep k R₀ O} {η' : Periodic.Cat.Rep k R₁ O'}
    (g : η.Geometry L K) (g' : η'.Geometry L' K')


include g g'

theorem recover_uniform_full
    (p : Periodic.Cat.Path Z.world Z'.world) :
    A.normalized.Recovered B.normalized :=
  A.recover_uniform_cut B s Z Z' K K' sourceMF targetMF H (g.restricted g' p)

theorem recover_uniform_nested {M₀ : O} {M₁ : O'}
    (non : ¬ Module.Free R₀ (η.T M₀)) (non' : ¬ Module.Free R₁ (η'.T M₁))
    (p : Periodic.Cat.Path (Z.full (L.thickOf M₀)).world (Z'.full (L'.thickOf M₁)).world) :
    A.normalized.Recovered B.normalized :=
  A.recover_uniform_cut B s Z Z' K K' sourceMF targetMF H (g.fromThick g' non non' p)

#print axioms recover_uniform_cut
#print axioms recover_uniform_full
#print axioms recover_uniform_nested
#check recover_uniform_cut
#check recover_uniform_full


end Split
end HigherReconstruction.Characteristic.K.HExt.Polar
end
