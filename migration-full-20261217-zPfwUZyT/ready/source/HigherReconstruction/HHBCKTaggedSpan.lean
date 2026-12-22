import HigherReconstruction.HHCOSWindowPresentation
import HigherReconstruction.HHCOSSpan

/-! §5.3. Strictification commutes with the two *selected* presentation
edges, on every Taylor coefficient and on the specified H⁰ arrow.
No matching of a strict leg with the minimal operations is postulated. -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS
open BarTriangular BarCoderivation BarVariation BarMarked
  BarBianchi BarDesuspension BarStageRestriction BarNormalizedDefect BarConcreteLifting
  HHBarMap HHArityCone DGSide Rebase
universe u
set_option maxHeartbeats 1250000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 100000
variable {k R S Q A B J : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring S] [Algebra k S] [Ring Q] [Algebra k Q] {φ : R ≃ₐ[k] S}
  {M : Model k A R} {N : Model k B S} {U : Model k J S}
  {Q₁ J₁ : Type u} [Ring Q₁] [Algebra k Q₁] {U₁ : Model k J₁ R}
  {P₁ : DGSide U₁ Q₁} {P₂ : DGSide U Q}
  (t : Transition M U₁) (s : Transition N U)
  (qi : Function.Bijective (Unary.onH (M.d₁_unary U₁ t.amap)))
  (qi' : Function.Bijective (Unary.onH (N.d₁_unary U s.amap)))
  (m : ∀ a, M.m [a] = 0) (n : ∀ b, N.m [b] = 0)
  {X Y : AlgebraDG k} {source : H X 0 → R} {target : H Y 0 → S}
  (l : Tagged P₁ (X:=X) source) (r : Tagged P₂ (X:=Y) target)

include qi qi' n in
theorem taggedRealization (E : Envelope M m) (F : Iso φ M N) :
    ∃ (left : Edge E.D X) (right : Edge E.D Y),
      (∀ w, left.f.alg (E.η w) = l.edge.f.alg (P₁.taylorQ t w)) ∧
      (∀ w, right.f.alg (E.η w) = r.edge.f.alg (composite P₂ s F w)) ∧
      ∀ z, target (right.equiv 0 z) = φ (source (left.equiv 0 z)) := by
  obtain ⟨f,g,ef,eg,qf,qg,h⟩ := realize (P₁:=P₁) (P₂:=P₂) t s qi qi' m n E F
  refine ⟨⟨f.thenMap l.edge.f,f.quasi_comp l.edge.f qf l.edge.qi⟩,
    ⟨g.thenMap r.edge.f,g.quasi_comp r.edge.f qg r.edge.qi⟩,?_,?_,?_⟩
  · intro w
    exact congrArg l.edge.f.alg (LinearMap.congr_fun ef w)
  · intro w
    exact congrArg r.edge.f.alg (LinearMap.congr_fun eg w)
  · intro z
    change target ((g.thenMap r.edge.f).onH 0 z) =
      φ (source ((f.thenMap l.edge.f).onH 0 z))
    rw [StrictDG.thenMap_H,StrictDG.thenMap_H]
    exact (r.atZero _).trans ((h z).trans (congrArg φ (l.atZero _).symm))

#print axioms taggedRealization
end HigherReconstruction.HHPrimitive.COS
end
