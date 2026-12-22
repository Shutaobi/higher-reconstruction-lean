import HigherReconstruction.PeifferPerfectPath
import HigherReconstruction.PeifferSingularGenerator
import HigherReconstruction.PeifferNCCRCriterion

/-! # Single-side categorical inputs in the geometric application
The source and the singularity enhancement are independent. The
distinguished source object maps to the actual image of G; its
generation in the target is proved from the e-part argument.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
universe u v
attribute [local instance] neActual
variable {k T U G H : Type u} [Field k] [CommRing T] [CommRing U]
  [Algebra k T] [Algebra k U] [IsLocalRing T] [IsLocalRing U]
  [IsNoetherianRing T] [IsNoetherianRing U]
  [AddCommGroup G] [AddCommGroup H]
  [Module k G] [Module k H] [Module T G] [Module U H]
  [IsScalarTower k T G] [IsScalarTower k U H]
  [Module.Finite T G] [Module.Finite U H]
  [Nontrivial G] [Nontrivial H] [IsEmpty (Corner T G)] [IsEmpty (Corner U H)]
  {K : Cat.Perfect.{u,v} k} {a : Inputs ((C T G).data k) T} {b : Inputs ((C U H).data k) U}


structure Enhanced (K : Cat.Perfect.{u,v} k) (a : Inputs ((C T G).data k) T) where
  perf : Cat.World.{u,v} k
  sg : Cat.World.{u,v} k
  Γ : ∀ (N : Type u) [AddCommGroup N] [Module T N] [Module.Finite T N], sg.O
  image : ExactImage T sg.G Γ
  reps : ExactImage.Covers T sg.G Γ
  free : sg.G.IsZero (Γ T)
  shifts : sg.G.Shifts
  cones : sg.G.Cones
  resolution : ThreeBound T (Module.End T (T × G))ᵐᵒᵖ
  model : Cat.DG.Model perf.B
  f : perf.O → sg.O
  F : Cat.Functor perf.G sg.G f
  Q : perf.O
  comparison : Cat.DG.Presentation a.booth perf.B sg.B F Q (Γ G)
  universal : model.Target sg.B (f Q)
  keller : K.Keller model Q

namespace Enhanced
variable (x : Enhanced K a) (y : Enhanced K b)

theorem generates : x.sg.G.Generator (x.Γ G) :=
  x.image.singular x.shifts x.cones x.reps x.free G x.resolution

omit [IsNoetherianRing T] [IsNoetherianRing U] in
theorem morita (z : Zigzag (full ((C T G).data k)) (full ((C U H).data k))) :
    ∃ p : Cat.Path x.perf y.perf, p.Models x.model y.model :=
  K.between x.keller y.keller x.comparison.generator y.comparison.generator
    x.comparison.source y.comparison.source z

theorem categories (z : Zigzag (full ((C T G).data k)) (full ((C U H).data k))) :
    Nonempty (Cat.Path x.sg y.sg) := by
  obtain ⟨p,h⟩ := x.morita y z
  exact (Cat.DG.Model.full x.comparison y.comparison a.period b.period x.universal y.universal
    p h x.generates y.generates).2.2

theorem full_path {φ : (C T G).A k ≃ₐ[k] (C U H).A k}
    (over : fullOver ((C T G).data k) ((C U H).data k) φ) :
    Nonempty (Cat.Path x.sg y.sg) := by
  obtain ⟨p,_⟩ := over
  exact x.categories y p

#print axioms generates
#print axioms categories
end Enhanced
end HigherReconstruction.PeifferBar.Adjoined

