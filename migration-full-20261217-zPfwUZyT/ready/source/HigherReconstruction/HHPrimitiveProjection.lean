import HigherReconstruction.HHPrimitiveSequence

/-!
# §4: cohomology through a truncation

The graded section j of π:E→P_n E need not be a chain map. Projection
injects on HH^{d+1} and is an isomorphism on HH^d. Hence the high
vanishing used on the truncated target is a consequence, not an extra
Ext hypothesis. Here n=d−1 and q=−d as before.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k R A B X : Type u} [Field k] [Ring R] [Algebra k R] [AddCommGroup X] [Module k X]
  {q p : ℤ} {M : Model k A R} {N : Model k B R} {D : Actions k R X}


structure Window (M : Model k A R) (N : Model k B R) (q : ℤ) where
  proj : Transition M N
  j : Arrays k B A
  gr : Graded N.g M.g j
  st : Strict N.u M.u j
  pj : (expand proj.f).comp (expand j) = LinearMap.id
  jp : (expand j).comp (expand proj.f) = stage M.g q

namespace Window
variable (w : Window M N q) (D : Actions k R X)

theorem pull_inj (p : ℤ) : Function.Injective (pull (V := X) w.proj.grade w.proj.strict p) := by
  suffices Function.LeftInverse (pull w.gr w.st p) (pull (V := X) w.proj.grade w.proj.strict p) from
    this.injective
  intro z
  apply Subtype.ext
  change (z.val.comp (expand w.proj.f)).comp (expand w.j) = z.val
  rw [LinearMap.comp_assoc,w.pj,LinearMap.comp_id]

theorem pull_section (z : cochains k X M.g M.u p) (hp : p ≤ -q) :
    pull w.proj.grade w.proj.strict p (pull w.gr w.st p z) = z := by
  apply Subtype.ext
  change (z.val.comp (expand w.j)).comp (expand w.proj.f) = z.val
  rw [LinearMap.comp_assoc,w.jp]
  have low := below_early (M := M) (q := q-1) z (by omega)
  unfold Below at low
  rwa [sub_add_cancel] at low

theorem descend (z : cochains k X M.g M.u p) (v : cochains k X N.g N.u (p+1))
    (hp : p ≤ -q) (e : d M D p z = pull w.proj.grade w.proj.strict (p+1) v) :
    d N D p (pull w.gr w.st p z) = v := by
  apply w.pull_inj
  rw [← d_pull M D N w.proj.grade w.proj.strict w.proj.id0 w.proj.amap,
    w.pull_section _ hp,e]

theorem injective (hp : p ≤ -q) : Function.Injective ((w.proj.linearPullback D).onH p) := by
  apply ((w.proj.pullback D).injective_iff p).mpr
  intro v _ z e
  exact ⟨pull w.gr w.st p z,w.descend D z v hp e⟩

theorem surjective (hp : p+1 ≤ -q) : Function.Surjective ((w.proj.linearPullback D).onH p) := by
  apply ((w.proj.pullback D).surjective_iff p).mpr
  intro z hz
  refine ⟨pull w.gr w.st (p+1) z,0,?_,?_⟩
  · exact w.descend D z 0 hp (by rw [map_zero]; exact hz)
  · rw [map_zero,zero_add]
    exact w.pull_section z hp

def comparison (hp : p+1 ≤ -q) :
    (linearBar N D).H p ≃ₗ[k] (linearBar M D).H p :=
  LinearEquiv.ofBijective _ ⟨w.injective D (by omega),w.surjective D hp⟩

#print axioms pull_section
#print axioms descend
#print axioms injective
#print axioms comparison
end Window
end HigherReconstruction.HHPrimitive

