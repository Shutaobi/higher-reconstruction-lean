import HigherReconstruction.PeifferPresentation
import HigherReconstruction.HHPeriodRealized

noncomputable section
namespace HigherReconstruction.PeifferBar
open HHPrimitive PeifferLinear PeifferBridge TwoTerm
open HHPrimitive.COS HHBarMap.DGSide Periodic
namespace Adjoined

universe u
variable {k Λ Λ' : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  [Ring Λ'] [Algebra k Λ']

/-- Conjugate the *specified* full h-adjoined zigzag by the two genuine
connective Booth edges. The cohomology read uses the original comparison,
and the degree-zero read uses the same given marking, not a new isomorphism.
No claim is made about a zigzag between the untruncated periodic targets. -/
theorem originalMarkedConnectiveBooth43 (W : HAdjoin.Data k Λ) (Z : HAdjoin.Data k Λ')
    {L L' : AlgebraDG k} (b : Booth (full W) L) (b' : Booth (full Z) L')
    (φ : W.words.fragment.H0 ≃ₐ[k] Z.words.fragment.H0)
    (z : Zigzag (full W) (full Z))
    (hz : ∀ x, fullH0 Z (z.equiv 0 x) = φ (fullH0 W x)) :
    let a := b.edge (full_nonpositive W)
    let a' := b'.edge (full_nonpositive Z)
    ∃ q : Zigzag L.tau L'.tau,
      (∀ (i : ℤ) (x : H (full W) i),
        L'.incl.onH i (q.equiv i (a.equiv i x)) = b'.xi.onH i (z.equiv i x)) ∧
      (∀ y : H L.tau 0,
        fullH0 Z ((a'.equiv 0).symm (q.equiv 0 y)) = φ (fullH0 W ((a.equiv 0).symm y))) := by
  intro a a'
  refine ⟨COS.move a a' z, ?_, ?_⟩
  · intro i x
    rw [COS.move_eval, Edge.equiv_apply]
    have e := congrArg (fun t => t.onH i (z.equiv i x)) (b'.square (full_nonpositive Z))
    change (a'.f.thenMap L'.incl).onH i (z.equiv i x) = b'.xi.onH i (z.equiv i x) at e
    rw [StrictDG.thenMap_H] at e
    exact e
  · intro y
    obtain ⟨x, rfl⟩ := (a.equiv 0).surjective y
    simpa only [COS.move_eval, LinearEquiv.symm_apply_apply] using hz x

#print axioms originalMarkedConnectiveBooth43
end Adjoined
end HigherReconstruction.PeifferBar
end
