import HigherReconstruction.JQSource

/-!
# The arity-two correction term is a boundary, not zero on chains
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

namespace Bare
variable (s : Bare U)

/-- The output is not a minimal algebra. The coefficient f₂ occurs with
the target differential and may only be discarded after projection. -/
theorem pair (a b : s.J) (h : s.g a = -1) :
    unary s.f (s.m [a,b]) =
      -targetPair U.g U.m (s.f [a]) (s.f [b]) + U.d₁ (s.f [a,b]) := by
  have e := LinearMap.congr_fun s.commute (word [a,b])
  rw [LinearMap.comp_apply,LinearMap.comp_apply,expand_pair,map_add,
    insertion_pair _ s.minimal,expand_letter] at e
  have p (y : Letters k I) : corestrict (letter y) = y :=
    LinearMap.congr_fun Model.corestrict_letter_id y
  have q : corestrict (U.b (letter (s.f [a,b]))) = U.d₁ (s.f [a,b]) := by
    rw [← LinearMap.comp_apply,Model.b,corestrict_insertion,HHBarMap.taylor_letter]
  have r : corestrict (U.b (letter (s.f [a]) * letter (s.f [b]))) =
      -targetPair U.g U.m (s.f [a]) (s.f [b]) := by
    rw [← LinearMap.comp_apply,Model.b,signed_binary _ U.g (targetPair U.g U.m) (pair_sign _),
      parityLetter_grade U.g (s.g a) _ (s.wt a),h,sign_neg_one,neg_one_smul,
      map_neg,LinearMap.neg_apply]
  have z := congrArg corestrict e
  rwa [map_add,r,q,p,eq_comm] at z

theorem projBoundary (x : Letters k I) : U.proj (U.d₁ x) = 0 := by
  have eq : U.proj.comp U.d₁ = 0 := by
    apply ext_letter
    intro a
    rw [LinearMap.comp_apply,Model.d₁,unary_single,U.projUnary]
    rfl
  exact LinearMap.congr_fun eq x

theorem projPair (a b : s.J) (ha : s.g a = -1) :
    s.projection (s.m [a,b]) =
      -(s.projection (Finsupp.single a 1) * s.projection (Finsupp.single b 1)) := by
  rw [s.projected,s.projected,projection,LinearMap.comp_apply,s.pair _ _ ha,
    map_add,projBoundary,add_zero,map_neg,Rebase.proj_product]

#print axioms pair
#print axioms projBoundary
#print axioms projPair
end Bare
end HigherReconstruction.PeifferBar.NCCR
