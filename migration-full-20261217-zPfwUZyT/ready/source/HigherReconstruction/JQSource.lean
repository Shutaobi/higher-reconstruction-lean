import HigherReconstruction.PeifferThreeData
import HigherReconstruction.PeifferPresentation
import HigherReconstruction.HHRebaseBinary
import HigherReconstruction.HHPrimitiveBinary

/-!
# Unlabelled strictly unital minimal transfer

The source is not a Model over R: it has no projection to R at all.
The target need not be minimal. The only homological input is quasi-
isomorphism of the actual unary coefficient, in the usual cycle test.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR
open BarTriangular BarCoderivation BarVariation BarMarked
  BarBianchi BarDesuspension BarStageRestriction BarNormalizedDefect
  BarConcreteLifting HHBarMap HHArityCone
open HHPrimitive HHPrimitive.COS
universe u
variable {k R I : Type u} [Field k] [Ring R] [Algebra k R]
  {U : Model k I R}
set_option maxHeartbeats 1100000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 170000

/-- Strict-unital Kadeishvili data, with no marking on the source. -/
structure Bare (U : Model k I R) where
  J : Type u
  g : J → ℤ
  unit : J
  m : List J → Letters k J
  grade : ∀ w, w ≠ [] → ∀ a ∈ (m w).support, g a = degree g w + 1
  unitGrade : g unit = -1
  minimal : ∀ a, m [a] = 0
  unitLeft : ∀ a, m [unit,a] = - Finsupp.single a 1
  unitRight : ∀ a, m [a,unit] = koszulSign k (g a) • Finsupp.single a 1
  unitHigher : ∀ w, unit ∈ w → 3 ≤ w.length → m w = 0
  square : (insertionBar g m).comp (insertionBar g m) = 0
  f : List J → Letters k I
  weight : Graded g U.g f
  strict : Strict unit U.u f
  commute : U.b.comp (expand f) = (expand f).comp (insertionBar g m)
  qi : HHBarMap.Quasi (unary m) U.d₁ (unary f)

namespace Bare
variable (s : Bare U)

theorem vanishing : unary s.m = 0 := by
  apply ext_letter
  intro a
  rw [unary_single,s.minimal]
  rfl

theorem wt (a : s.J) : ∀ i ∈ (s.f [a]).support, U.g i = s.g a := by
  intro i hi
  simpa only [degree,List.map_singleton,List.sum_singleton] using
    s.weight [a] (by simp) i hi

theorem hits (a : s.J) : s.f [a] ≠ 0 := by
  intro e
  have eq : unary s.f (Finsupp.single a 1) = U.d₁ 0 := by
    rw [unary_single,e,map_zero]
  obtain ⟨x,hx⟩ := s.qi.inj _ (by rw [s.vanishing];rfl) _ eq
  rw [s.vanishing,LinearMap.zero_apply] at hx
  exact one_ne_zero (Finsupp.single_eq_zero.mp hx)

theorem nonpos (a : s.J) : s.g a ≤ -1 := by
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr (s.hits a)
  rw [← s.wt a i hi]
  exact U.nonpos i

def projection : Letters k s.J →ₗ[k] R := U.proj.comp (unary s.f)

theorem projected (a : s.J) :
    s.projection (Finsupp.single a 1) = U.proj (s.f [a]) := by
  rw [projection,LinearMap.comp_apply,unary_single]

theorem projUnit : s.projection (Finsupp.single s.unit 1) = 1 := by
  rw [s.projected,s.strict.unit,U.projUnit]

theorem projGrade (a : s.J) (h : s.g a ≠ -1) :
    s.projection (Finsupp.single a 1) = 0 := by
  rw [s.projected]
  exact U.proj_kill _ (fun i hi => (s.wt a i hi) ▸ h)

#print axioms hits
#print axioms nonpos
#print axioms projUnit
#print axioms projGrade
end Bare
end HigherReconstruction.PeifferBar.NCCR
