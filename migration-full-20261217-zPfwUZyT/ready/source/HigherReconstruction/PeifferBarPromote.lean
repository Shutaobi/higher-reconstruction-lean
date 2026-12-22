import HigherReconstruction.HHRebaseArrow
import HigherReconstruction.HHCOSCohomology
import HigherReconstruction.HHCOSPath

/-! # Recover the very same H⁰ label from comparisons on cohomology -/
noncomputable section
namespace HigherReconstruction.PeifferBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarNormalizedDefect HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k I J : Type u} [Field k]

open HigherReconstruction.HHPrimitive.Rebase HigherReconstruction.HHPrimitive
  HigherReconstruction.BarConcreteLifting HigherReconstruction.BarDesuspension

namespace Fixed
variable {A B R S Q Q' : Type u}
  [Ring R] [Ring S] [Algebra k R] [Algebra k S]
  [Ring Q] [Ring Q'] [Algebra k Q] [Algebra k Q']
  {U : Model k I R} {V : Model k J S} {M : Model k A R} {N : Model k B S}
  (φ : R ≃ₐ[k] S) (f : Arrow M N)

theorem promote (z : f.f [] = 0) (bij : Function.Bijective (unary f.f))
    (real : Realizes φ M N f.f) :
    ∃ iso : Iso φ M N, iso.f = f.f := by
  obtain ⟨g,e,l,r⟩ := Coal.inverse_transition (f.common φ real) z bij
  exact ⟨⟨f.f,g.f,z,e,f.grade,g.grade,f.strict,g.strict,f.commute,g.amap,l,r,real⟩,rfl⟩

variable (P : DGSide U Q) (P' : DGSide V Q')
  (s : Transition M U) (t : Transition N V) (m : ∀ i, M.m [i] = 0) (n : ∀ j, N.m [j] = 0)
  (p : COS.Zigzag (COS.side P) (COS.side P'))

theorem realize_path
    (over : ∀ h, COS.project P' (p.equiv 0 h) = φ (COS.project P h))
    (onclass : ∀ x : Top k M.g (-1),
      COS.classes (COS.taylor P' t) n (-1) (topUnary (-1) f.grade x) =
        p.equiv 0 (COS.classes (COS.taylor P s) m (-1) x)) :
    Realizes φ M N f.f := by
  intro i hi
  have mem : Finsupp.single i (1:k) ∈ M.zeroLetters := by
    apply (M.mem_zeroLetters _).mpr
    intro j hj
    exact (congrArg M.g ((Finsupp.mem_support_single j i (1:k)).mp hj).1).trans hi
  let x : Top k M.g (-1) := ⟨_,mem⟩
  have e := congrArg (COS.project P') (onclass x)
  rw [COS.project_class,over,COS.project_class] at e
  change N.proj (unary f.f (Finsupp.single i 1)) = φ (M.proj (Finsupp.single i 1)) at e
  rw [unary_single] at e
  exact e

theorem promote_path
    (over : ∀ h, COS.project P' (p.equiv 0 h) = φ (COS.project P h))
    (z : f.f [] = 0) (bij : Function.Bijective (unary f.f))
    (onclass : ∀ q (x : Top k M.g q),
      COS.classes (COS.taylor P' t) n q (topUnary q f.grade x) =
        p.equiv (q+1) (COS.classes (COS.taylor P s) m q x)) :
    ∃ iso : Iso φ M N, iso.f = f.f :=
  promote φ f z bij (realize_path φ f P P' s t m n p over (onclass (-1)))

#print axioms promote
#print axioms promote_path
end Fixed
end HigherReconstruction.PeifferBar

