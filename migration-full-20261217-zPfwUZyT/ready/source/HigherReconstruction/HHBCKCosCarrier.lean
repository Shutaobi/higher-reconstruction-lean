import HigherReconstruction.HHCOSHomModel
import HigherReconstruction.HHBCKTaggedSpan

/-! Retain both unit-adjunction equations on the literal underlying algebras
of homogeneous basis presentations. Read all degrees of the span as the
two-edge path, and in degree zero through the original linear labels. -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS
open BarTriangular BarCoderivation BarVariation BarMarked
  BarBianchi BarDesuspension BarStageRestriction BarNormalizedDefect BarConcreteLifting
  HHBarMap HHArityCone DGSide Rebase
universe u
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 100000

variable {k R S A : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring S] [Algebra k S] {M : Model k A R} {m : ∀ i, M.m [i] = 0}
  {X Y : AlgebraDG k}

structure AdjointPair (E : Envelope M m) (φ : R ≃ₐ[k] S)
    (source : H X 0 ≃ₗ[k] R) (target : H Y 0 ≃ₗ[k] S)
    (p : Words k A →ₗ[k] X.T) (q : Words k A →ₗ[k] Y.T) where
  left : Edge E.D X
  right : Edge E.D Y
  toSource : left.f.alg.toLinearMap.comp E.η = p
  toTarget : right.f.alg.toLinearMap.comp E.η = q
  mark : ∀ z, target (right.equiv 0 z) = φ (source (left.equiv 0 z))

namespace AdjointPair
variable {E : Envelope M m} {φ : R ≃ₐ[k] S}
  {source : H X 0 ≃ₗ[k] R} {target : H Y 0 ≃ₗ[k] S}
  {p : Words k A →ₗ[k] X.T} {q : Words k A →ₗ[k] Y.T}
  (v : AdjointPair E φ source target p q)

theorem induced :
    ((v.left.equiv 0).trans source).symm.trans
      ((v.right.equiv 0).trans target) = φ.toLinearEquiv := by
  let l := (v.left.equiv 0).trans source
  apply LinearEquiv.ext
  intro x
  change target (v.right.equiv 0 (l.symm x)) = φ x
  exact (v.mark (l.symm x)).trans (congrArg φ (l.apply_symm_apply x))

def path : Zigzag X Y := ((Zigzag.nil X).bwd v.left).fwd v.right

theorem through (i : ℤ) (z : H E.D i) :
    v.path.equiv i (v.left.equiv i z) = v.right.equiv i z := by
  rw [path,Zigzag.equiv_fwd,Zigzag.equiv_bwd,Zigzag.equiv_nil]
  change v.right.equiv i ((v.left.equiv i).symm (v.left.equiv i z)) = v.right.equiv i z
  rw [LinearEquiv.symm_apply_apply]

theorem prescribed (y : H X 0) : target (v.path.equiv 0 y) = φ (source y) := by
  obtain ⟨z,rfl⟩ := (v.left.equiv 0).surjective y
  rw [v.through]
  exact v.mark z

end AdjointPair

theorem basisRealization {B : Type u} {N : Model k B S} {φ : R ≃ₐ[k] S}
    (bx : HomBasis X) (cy : HomBasis Y)
    (px : Augmentation X R) (py : Augmentation Y S)
    (source : H X 0 ≃ₗ[k] R) (target : H Y 0 ≃ₗ[k] S)
    (hx : ∀ z : At.cycles X.W X.d 0, source ((At.boundaries X.W X.d 0).mkQ z) = px.π z.val)
    (hy : ∀ z : At.cycles Y.W Y.d 0, target ((At.boundaries Y.W Y.d 0).mkQ z) = py.π z.val)
    (t : Transition M (bx.model px)) (s : Transition N (cy.model py))
    (qt : Function.Bijective (Unary.onH (M.d₁_unary (bx.model px) t.amap)))
    (qs : Function.Bijective (Unary.onH (N.d₁_unary (cy.model py) s.amap)))
    (n : ∀ j, N.m [j] = 0) (E : Envelope M m) (F : Iso φ M N) :
    Nonempty (AdjointPair E φ source target ((bx.presentation px).taylorQ t)
      (composite (cy.presentation py) s F)) := by
  obtain ⟨f,g,ef,eg,h⟩ := taggedRealization
    (P₁:=bx.presentation px) (P₂:=cy.presentation py)
    (source:=source) (target:=target)
    t s qt qs m n (bx.tag px source hx) (cy.tag py target hy) E F
  refine ⟨⟨f,g,?_,?_,h⟩⟩
  · apply LinearMap.ext
    intro w
    exact ef w
  · apply LinearMap.ext
    intro w
    exact eg w

#print axioms AdjointPair.induced
#print axioms AdjointPair.through
#print axioms AdjointPair.prescribed
#print axioms basisRealization
end HigherReconstruction.HHPrimitive.COS
end
