import HigherReconstruction.PeifferOrdNCCR
import HigherReconstruction.PeifferEnhanced

/-! # Geometric inputs excluding any generation or projective-resolution premise -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
universe u v
attribute [local instance] neActual Corner.finite
variable {k T U G H : Type u} [Field k] [CommRing T] [CommRing U]
  [Algebra k T] [Algebra k U] [IsLocalRing T] [IsLocalRing U]
  [IsNoetherianRing T] [IsNoetherianRing U]
  [AddCommGroup G] [AddCommGroup H]
  [Module k G] [Module k H] [Module T G] [Module U H]
  [IsScalarTower k T G] [IsScalarTower k U H]
  [Module.Finite T G] [Module.Finite U H]
  [Nontrivial G] [Nontrivial H] [IsEmpty (Corner T G)] [IsEmpty (Corner U H)]
  {K : Cat.Perfect.{u,v} k} {a : OrdinaryNCCR ((C T G).data k) T} {b : OrdinaryNCCR ((C U H).data k) U}


structure Geometric (K : Cat.Perfect.{u,v} k) (a : OrdinaryNCCR ((C T G).data k) T) where
  perf : Cat.World.{u,v} k
  sg : Cat.World.{u,v} k
  Γ : ∀ (N : Type u) [AddCommGroup N] [Module T N] [Module.Finite T N], sg.O
  image : ExactImage T sg.G Γ
  reps : ExactImage.Covers T sg.G Γ
  free : sg.G.IsZero (Γ T)
  shifts : sg.G.Shifts
  cones : sg.G.Cones
  model : Cat.DG.Model perf.B
  f : perf.O → sg.O
  F : Cat.Functor perf.G sg.G f
  Q : perf.O
  comparison : Cat.DG.Presentation a.booth perf.B sg.B F Q (Γ G)
  universal : model.Target sg.B (f Q)
  keller : K.Keller model Q


namespace Geometric
variable (x : Geometric K a)

def enhanced : Enhanced K a.inputs where
  perf := x.perf
  sg := x.sg
  Γ := x.Γ
  image := x.image
  reps := x.reps
  free := x.free
  shifts := x.shifts
  cones := x.cones
  resolution := a.ordinary_resolution
  model := x.model
  f := x.f
  F := x.F
  Q := x.Q
  comparison := x.comparison
  universal := x.universal
  keller := x.keller

theorem generates : x.sg.G.Generator (x.Γ G) :=
  x.enhanced.generates

#print axioms enhanced
#print axioms generates
end Geometric
end HigherReconstruction.PeifferBar.Adjoined

