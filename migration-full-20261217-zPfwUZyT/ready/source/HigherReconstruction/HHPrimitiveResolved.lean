import HigherReconstruction.HHPrimitiveNormal
import HigherReconstruction.HHBarResolved

/-!
# §4: the actual lift with an independent simple-right-module resolution

All choices of K-projective dg resolutions typed by HHBarMap.Resolution
are allowed. In particular no equivalence of arbitrary types or of
cohomology groups is a hypothesis. The high Ext bound is stated
directly on Hom from the independently chosen family.
-/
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


/-- The test complex depends on the *first* simple only, as it should. -/
abbrev Resolutions (P : DGSide N Q) :=
  ∀ i : SimpleRight k R, Resolution P (rightAct k R i.carrier)

variable {P} (L : Resolutions P)
abbrev pairExt (i : Pair k R) (r : ℤ) :=
  resolvedExt (L i.1) (rightAct k R i.2.carrier) r

theorem resolved_comparison (eig : EigenInput k) (t : Transition M N)
    (minimal : M.d₁ = 0) (qi : Function.Bijective (Unary.onH (M.d₁_unary N t.amap)))
    (p : ℤ) : (barDifferential M).SimpleComparison p (fun i => pairExt L i (p+1)) := by
  intro W _ _ _ _ _ _
  obtain ⟨E⟩ := simple_as_Hom k R W eig
  refine ⟨E.pair, ⟨(E.transportH M p).trans ?_⟩⟩
  unfold pairExt resolvedExt
  rw [show p+1-1 = p by omega]
  exact (eq42Resolved (L E.source) (rightAct k R E.target.carrier) t minimal qi p).toEquiv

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
theorem resolved_lift (eig : EigenInput k) (t : Transition M N)
    (qi : Function.Bijective (Unary.onH (M.d₁_unary N t.amap)))
    (cutoff : ℤ) (above : cutoff < -q+1)
    (bound : ∀ i r, cutoff < r → Subsingleton (pairExt L i r)) :
    ∃ c : Arrays k A B, IsStrictLift M.g h q M.u M.m n f u' c ∧
      (expand c).comp (stage M.g q) = expand c ∧ Coal (expand c) ∧
      (barOnStage h q n).comp (expand c) = (expand c).comp (barOnStage M.g q M.m) :=
  s.central_lift_cmp a₀ I hI residue finite
    (resolved_comparison L eig t s.minimal_d₁ qi (-q)) (fun i => bound i _ above)

#print axioms resolved_comparison
#print axioms resolved_lift
end StageData
end HigherReconstruction.HHPrimitive

