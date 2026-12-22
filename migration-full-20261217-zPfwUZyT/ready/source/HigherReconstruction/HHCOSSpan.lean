import HigherReconstruction.HHCOSProjection

/-!
# A strict two-arrow dg zigzag with the specified H⁰ map

Both arrows start at one unital dg algebra. The map on H⁰ is computed
using the inverse on the left arrow, not by choosing an unconstrained
identification between the cohomology algebras.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone MulOpposite
open scoped TensorProduct
open DGSide Rebase

universe u
variable {k R S Q A B J : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring S] [Algebra k S] [Ring Q] [Algebra k Q] (φ : R ≃ₐ[k] S)
  {M : Model k A R} {N : Model k B S} {U : Model k J S}


variable {Q₁ J₁ : Type u} [Ring Q₁] [Algebra k Q₁] {U₁ : Model k J₁ R}
  {P₁ : DGSide U₁ Q₁} {P₂ : DGSide U Q}

/-- An actual span Q₁ ← D → Q₂ of unital dg quasi-isomorphisms.
The last equation is on all degree-zero cohomology classes of D. -/
structure Span (φ : R ≃ₐ[k] S) (P₁ : DGSide U₁ Q₁) (P₂ : DGSide U Q) where
  middle : AlgebraDG k
  left : StrictDG middle.W middle.d P₁.weight P₁.dQ
  right : StrictDG middle.W middle.d P₂.weight P₂.dQ
  qleft : left.QuasiIso
  qright : right.QuasiIso
  presents₁ : HHSemi.Presents P₁
  presents₂ : HHSemi.Presents P₂
  commutes : ∀ z, project P₂ (right.onH 0 z) = φ (project P₁ (left.onH 0 z))

namespace Span
variable {φ} (X : Span φ P₁ P₂)

def H₁ : At.H X.middle.W X.middle.d 0 ≃ₗ[k] R :=
  LinearEquiv.ofBijective ((project P₁).comp (X.left.onH 0))
    ((project_bijective P₁ X.presents₁).comp (X.qleft 0))

def H₂ : At.H X.middle.W X.middle.d 0 ≃ₗ[k] S :=
  LinearEquiv.ofBijective ((project P₂).comp (X.right.onH 0))
    ((project_bijective P₂ X.presents₂).comp (X.qright 0))

theorem induced : X.H₁.symm.trans X.H₂ = φ.toLinearEquiv := by
  apply LinearEquiv.ext
  intro r
  change X.H₂ (X.H₁.symm r) = φ r
  have h : X.H₂ (X.H₁.symm r) = φ (X.H₁ (X.H₁.symm r)) := X.commutes _
  rwa [X.H₁.apply_symm_apply] at h

theorem cycle (x : At.cycles X.middle.W X.middle.d 0) :
    P₂.π (X.right.alg x.val) = φ (P₁.π (X.left.alg x.val)) := by
  have h := X.commutes ((At.boundaries X.middle.W X.middle.d 0).mkQ x)
  rw [StrictDG.onH_mk,StrictDG.onH_mk,project_mk,project_mk] at h
  exact h

end Span

variable {φ}
  (t : Transition M U₁) (s : Transition N U)
  (qi : Function.Bijective (Unary.onH (M.d₁_unary U₁ t.amap)))
  (qi' : Function.Bijective (Unary.onH (N.d₁_unary U s.amap)))
  (m : ∀ a, M.m [a] = 0) (n : ∀ b, N.m [b] = 0)
  (coords : Function.Bijective M.zeroCoordinates)
  (coords' : Function.Bijective N.zeroCoordinates)

set_option maxHeartbeats 320000 in
include qi qi' n in
theorem realize (E : Envelope M m) (F : Iso φ M N) :
    ∃ (f : StrictDG E.D.W E.D.d P₁.weight P₁.dQ)
      (g : StrictDG E.D.W E.D.d P₂.weight P₂.dQ),
    f.alg.toLinearMap.comp E.η = P₁.taylorQ t ∧
    g.alg.toLinearMap.comp E.η = composite P₂ s F ∧
    f.QuasiIso ∧ g.QuasiIso ∧
    ∀ z, project P₂ (g.onH 0 z) = φ (project P₁ (f.onH 0 z)) := by
  obtain ⟨f,ef,qf⟩ := adjoint E (taylor P₁ t) (laws P₁) (classes_bijective P₁ t m qi)
  obtain ⟨g,eg,qg⟩ := adjoint E (composite_taylor P₂ s F) (laws P₂)
    (composite_bijective P₂ s F m n qi')
  refine ⟨f,g,ef,eg,qf,qg,?_⟩
  intro z
  rw [← πAt_zero,← πAt_zero]
  exact adjoint_compare s n t m E F f g ef eg 0 z

set_option maxHeartbeats 260000 in
include qi qi' coords coords' n in
theorem strictify (cos : HasEnvelope M m) (F : Iso φ M N) :
    Nonempty (Span φ P₁ P₂) := by
  obtain ⟨E⟩ := cos
  obtain ⟨f,g,_,_,qf,qg,h⟩ := realize (P₁:=P₁) (P₂:=P₂) t s qi qi' m n E F
  exact ⟨⟨E.D,f,g,qf,qg,
    HHSemi.presents_minimal P₁ t (Cut.minUnary m) qi coords,
    HHSemi.presents_minimal P₂ s (Cut.minUnary n) qi' coords',h⟩⟩

end HigherReconstruction.HHPrimitive.COS
