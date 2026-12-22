import HigherReconstruction.HHRebaseIso
import HigherReconstruction.HHPrimitiveFinitePostnikov

/-!
# One given forward array between the two different stage alphabets

The conclusion asks for an actual full two-way bar isomorphism whose
forward array descends to the prescribed stage map. It does not
choose, or require as input, a compatible inverse on that stage.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Rebase
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone MulOpposite
open scoped TensorProduct

universe u
variable {k R S Q A B J : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring S] [Algebra k S] [Ring Q] [Algebra k Q] (φ : R ≃ₐ[k] S)
  {M : Model k A R} {N : Model k B S} {U : Model k J S}


structure Arrow (M : Model k A R) (N : Model k B S) where
  f : Arrays k A B
  grade : Graded M.g N.g f
  strict : Strict M.u N.u f
  commute : N.b.comp (expand f) = (expand f).comp M.b

def Arrow.common (a : Arrow M N) (h : Realizes φ M N a.f) : Transition M (model φ N) :=
  ⟨a.f,a.grade,a.strict,(realizes_iff φ _).mp h,a.commute⟩

variable {q : ℤ} (m : ∀ a, M.m [a] = 0) (n : ∀ b, N.m [b] = 0)
  (h : q ≤ -1) (a : Arrow (Cut.model M m h) (Cut.model N n h))

def Extension : Prop := ∃ u : Iso φ M N,
  (expand (Cut.down k N.g q)).comp (expand u.f) =
    (expand a.f).comp (expand (Cut.down k M.g q))

theorem extension_iff (hp : Realizes φ (Cut.model M m h) (Cut.model N n h) a.f) :
    Extension φ m n h a ↔
      Cut.Extends (M:=M) (N:=model φ N) m n h (a.common φ hp) := by
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨u.forward,u.backward,u.e,u.e',u.inv,u.inv',hu⟩
  · rintro ⟨u,v,e,e',i,j,f⟩
    exact ⟨⟨u.f,v.f,e,e',u.grade,v.grade,u.strict,v.strict,u.amap,v.amap,i,j,
      (realizes_iff φ _).mpr u.id0⟩,f⟩

end HigherReconstruction.HHPrimitive.Rebase
