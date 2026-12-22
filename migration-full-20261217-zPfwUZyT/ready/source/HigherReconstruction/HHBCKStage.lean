import HigherReconstruction.HHBCKEquation
import HigherReconstruction.HHPrimitiveNormal

/-! The strict stage lift of §4, now directly under the manuscript's
high-Ext vanishing on the actual localization. The coefficient
simple-pair comparison is constructed, not assumed. -/
noncomputable section
namespace HigherReconstruction.HHPrimitive
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarStageRestriction
  HigherReconstruction.BarNormalizedDefect HigherReconstruction.BarConcreteLifting
  HigherReconstruction.HHBarMap HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u v
variable {k R Q A B G : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] {M : Model k A R} {N : Model k G R} (P : DGSide N Q)



abbrev localizedPair (i : Pair k R) (r : ℤ) :=
  LiteralK.Ext P (rightAct k R i.1.carrier) (rightAct k R i.2.carrier) r

theorem localized_comparison (eig : EigenInput k) (t : Transition M N)
    (minimal : M.d₁ = 0) (qi : Function.Bijective (Unary.onH (M.d₁_unary N t.amap)))
    (p : ℤ) : (barDifferential M).SimpleComparison p (fun i => localizedPair P i (p+1)) := by
  intro W _ _ _ _ _ _
  obtain ⟨i,⟨e⟩⟩ := normal_comparison P eig t minimal qi p W
  exact ⟨i,⟨e.trans (LiteralK.fromNormal P (rightAct k R i.1.carrier)
    (rightAct k R i.2.carrier) (p+1))⟩⟩

namespace StageData
variable {h : B → ℤ} {q : ℤ} {n : Arrays k B B} {f : Arrays k A B} {u' : B}
  [Module (Env k R) (Top k h q)] [IsScalarTower k (Env k R) (Top k h q)]
  (s : StageData M h q n f u') (a₀ : PulledActions (h := h) (q := q) M n f)
  {C : Type u} [CommRing C] [Algebra k C] [Algebra C R] [IsScalarTower k C R]
  [IsNoetherianRing C] [Module.Finite C R] (I : Ideal C)
  [IsAdicComplete I C] (hI : I ≤ Ideal.jacobson ⊥)
  (residue : Function.Surjective (algebraMap k (C ⧸ I)))
  (finite : letI := leftModule k R (Top k h q); Module.Finite R (Top k h q))

include s a₀ hI residue finite in
theorem localized_lift (eig : EigenInput k) (t : Transition M N)
    (qi : Function.Bijective (Unary.onH (M.d₁_unary N t.amap)))
    (cutoff : ℤ) (above : cutoff < -q+1)
    (bound : ∀ i r, cutoff < r → Subsingleton (localizedPair P i r)) :
    ∃ c : Arrays k A B, IsStrictLift M.g h q M.u M.m n f u' c ∧
      (expand c).comp (stage M.g q) = expand c ∧ Coal (expand c) ∧
      (barOnStage h q n).comp (expand c) = (expand c).comp (barOnStage M.g q M.m) :=
  s.central_lift_cmp a₀ I hI residue finite
    (localized_comparison P eig t s.minimal_d₁ qi (-q)) (fun i => bound i _ above)


#print axioms localized_comparison
#print axioms localized_lift
end StageData
end HigherReconstruction.HHPrimitive
end
