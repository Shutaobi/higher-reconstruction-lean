import HigherReconstruction.HHPrimitiveCentral
import HigherReconstruction.HHBarObjects

/-!
# §4: from actual normalized dg Hom to a strict Postnikov lift

The Ext bound now refers to the cohomology of a specified normalized
dg Hom complex. There is no equivalence parameter in this interface.
The slice index is r−1 for cohomological degree r.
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


abbrev normalExt (i : Pair k R) (r : ℤ) :=
  (normalSystem P (rightAct k R i.1.carrier) (rightAct k R i.2.carrier)).H (r-1)

/-- The exact Q-side resolution interface from V16 is discharged. -/
def normalResolution (p : ℤ) : QResolution N (normalExt P) p := by
  intro i
  unfold normalExt
  rw [show p + 1 - 1 = p by omega]
  exact ((signedH P (rightAct k R i.1.carrier) (rightAct k R i.2.carrier) p).trans
    (normalFreeH P (rightAct k R i.1.carrier) (rightAct k R i.2.carrier) p).symm).toEquiv

/-- Use the concrete induced arity comparison and the normalized Hom
complex, rather than merely replacing both sides by cardinalities. -/
theorem normal_comparison (eig : EigenInput k) (t : Transition M N)
    (minimal : M.d₁ = 0) (qi : Function.Bijective (Unary.onH (M.d₁_unary N t.amap)))
    (p : ℤ) : (barDifferential M).SimpleComparison p (fun i => normalExt P i (p+1)) := by
  intro W _ _ _ _ _ _
  obtain ⟨E⟩ := simple_as_Hom k R W eig
  refine ⟨E.pair, ⟨(E.transportH M p).trans ?_⟩⟩
  unfold normalExt
  rw [show p + 1 - 1 = p by omega]
  exact (eq42Normal P (rightAct k R E.source.carrier) (rightAct k R E.target.carrier)
    t minimal qi p).toEquiv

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
theorem central_lift_cmp {J : Type*} {Ext : J → Type*}
    (cmp : (barDifferential M).SimpleComparison (-q) Ext)
    (bound : ∀ i, Subsingleton (Ext i)) :
    ∃ c : Arrays k A B, IsStrictLift M.g h q M.u M.m n f u' c ∧
      (expand c).comp (stage M.g q) = expand c ∧ Coal (expand c) ∧
      (barOnStage h q n).comp (expand c) = (expand c).comp (barOnStage M.g q M.m) := by
  obtain ⟨m,tk,tc,fm,_⟩ := central_data k R C (Top k h q) finite
  letI := finite_residue k C I residue
  exact s.adic_lift (pulled_ends s a₀) I hI cmp bound

include s a₀ hI residue finite in
theorem normal_lift (eig : EigenInput k) (t : Transition M N)
    (qi : Function.Bijective (Unary.onH (M.d₁_unary N t.amap)))
    (cutoff : ℤ) (above : cutoff < -q+1)
    (bound : ∀ i r, cutoff < r → Subsingleton (normalExt P i r)) :
    ∃ c : Arrays k A B, IsStrictLift M.g h q M.u M.m n f u' c ∧
      (expand c).comp (stage M.g q) = expand c ∧ Coal (expand c) ∧
      (barOnStage h q n).comp (expand c) = (expand c).comp (barOnStage M.g q M.m) :=
  s.central_lift_cmp a₀ I hI residue finite
    (normal_comparison P eig t s.minimal_d₁ qi (-q)) (fun i => bound i _ above)

#print axioms normalResolution
#print axioms normal_comparison
#print axioms central_lift_cmp
#print axioms normal_lift
end StageData
end HigherReconstruction.HHPrimitive

