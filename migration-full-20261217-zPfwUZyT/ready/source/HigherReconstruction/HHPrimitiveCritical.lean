import HigherReconstruction.HHPrimitiveCentral
import HigherReconstruction.HHPrimitiveCover
import HigherReconstruction.HHPrimitiveTranslate

/-!
# §4: simultaneous realization of the changes on the bimodule top

A prescribed cocycle is lifted on the nose. The map to the semisimple
top may also be given by all its labelled simple coordinates jointly:
then membership of each prescribed unary change in the image of actual
cocycles is enough. The lift being corrected is arbitrary but fixed.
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
variable {k R C A B G V W : Type u} [Field k] [Ring R] [Algebra k R]
  [CommRing C] [Algebra k C] [Algebra C R] [IsScalarTower k C R]
  [IsNoetherianRing C] [Module.Finite C R] (I : Ideal C)
  [IsAdicComplete I C] (hI : I ≤ Ideal.jacobson ⊥)
  (residue : Function.Surjective (algebraMap k (C ⧸ I)))
  {M : Model k A R} {N : Model k G R}
  {Ext : Pair k R → ℤ → Type v}
  (eig : EigenInput k) (t : Transition M N)
  (qi : Function.Bijective (Unary.onH (M.d₁_unary N t.amap)))
  (cutoff : ℤ) (bound : ∀ i r, cutoff < r → Subsingleton (Ext i r))
  [AddCommGroup W] [Module k W] [Module (Env k R) W] [IsScalarTower k (Env k R) W]

section Bar
variable [AddCommGroup V] [Module k V] [Module (Env k R) V] [IsScalarTower k (Env k R) V]

include hI residue eig qi bound in
/-- No module structure on W over the adic ring C is required. -/
theorem bar_closed_lift_iff (p : ℤ)
    (finite : letI := leftModule k R V; Module.Finite R V)
    (minimal : M.d₁ = 0) (resolution : QResolution N Ext p) (above : cutoff < p+1)
    (π : V →ₗ[Env k R] W) (onto : Function.Surjective π)
    (z₀ : cochains k W M.g M.u p) :
    d M (actions k R W) p z₀ = 0 ↔ ∃ z : cochains k V M.g M.u p,
      post M.g M.u p (π.restrictScalars k) z = z₀ ∧ d M (actions k R V) p z = 0 := by
  obtain ⟨m,tk,_,fm,te⟩ := central_data k R C V finite
  letI := finite_residue k C I residue
  exact (barDifferential M).closed_lift_iff π onto I hI
    (comparison_of_Q eig t minimal qi resolution) (fun i => bound i _ above) z₀
end Bar

namespace StageData
variable {h : B → ℤ} {q : ℤ} {ops' : Arrays k B B} {f : Arrays k A B} {u' : B}
  [Module (Env k R) (Top k h q)] [IsScalarTower k (Env k R) (Top k h q)]
  (s : StageData M h q ops' f u') (a₀ : PulledActions (h := h) (q := q) M ops' f)
  (finite : letI := leftModule k R (Top k h q); Module.Finite R (Top k h q))
  (resolution : QResolution N Ext (-q)) (above : cutoff < -q+1)
  (c : Arrays k A B) (lift : IsStrictLift M.g h q M.u M.m ops' f u' c)

include hI residue eig qi bound s a₀ finite resolution above lift in
/-- For the given origin c a strict translation with prescribed top
exists if and only if the prescribed top cochain is already closed. -/
theorem correct_given_iff (π : Top k h q →ₗ[Env k R] W) (onto : Function.Surjective π)
    (z₀ : cochains k W M.g M.u (-q)) :
    d M (actions k R W) (-q) z₀ = 0 ↔
    ∃ z : cochains k (Top k h q) M.g M.u (-q),
      post M.g M.u (-q) (π.restrictScalars k) z = z₀ ∧
      IsStrictLift M.g h q M.u M.m ops' f u' (c + coords (M := M) z) := by
  rw [bar_closed_lift_iff I hI residue eig t qi cutoff bound (-q) finite s.minimal_d₁
    resolution above π onto z₀]
  exact exists_congr fun z =>
    and_congr_right fun _ => (s.translated_iff (pulled_ends s a₀) c lift z).symm

variable {ι : Type u} {F : ι → Type u}
  [∀ i, AddCommGroup (F i)] [∀ i, Module k (F i)]
  [∀ i, Module (Env k R) (F i)] [∀ i, IsScalarTower k (Env k R) (F i)]

include hI residue eig qi bound s a₀ finite resolution above lift in
/-- The input on each projection is just membership of its prescribed
change in the image of unary evaluation of a cocycle. The correction
realizes all targets on the *same* strict map extending f. -/
theorem prescribe_unary (ρ : Top k h q →ₗ[Env k R] (∀ i, F i))
    (onto : Function.Surjective ρ) (u : ∀ i, A → F i)
    (image : ∀ i, ∃ z : cochains k (F i) M.g M.u (-q),
      d M (actions k R (F i)) (-q) z = 0 ∧
      ∀ a, M.g a = q → z.val (word [a]) = u i a) :
    ∃ c' : Arrays k A B, IsStrictLift M.g h q M.u M.m ops' f u' c' ∧
      (stage h (q+1)).comp (expand c') = (zeroLift h q f).comp (stage M.g (q+1)) ∧
      ∀ a, M.g a = q → ∃ x : Top k h q,
        corestrict (expand c' (word [a])) - corestrict (expand c (word [a])) =
          out k h q x ∧ ∀ i, ρ x i = u i a := by
  choose z hz hval using image
  have closed : d M (actions k R (∀ i, F i)) (-q) (Differential.assemble z) = 0 :=
    ((barDifferential M).assemble_closed_iff z).mpr hz
  obtain ⟨y,hy,hy'⟩ := (correct_given_iff I hI residue eig t qi cutoff bound
    s a₀ finite resolution above c lift ρ onto (Differential.assemble z)).mp closed
  refine ⟨_, hy', strict_lift_lower_diagram M.g h q M.u M.m ops' f u' M.nonpos s.gf _ hy', ?_⟩
  intro a ha
  refine ⟨y.val (word [a]), translated_difference (M := M) c y [a] (by simp), ?_⟩
  intro i
  exact (congrFun (LinearMap.congr_fun (congrArg Subtype.val hy) (word [a])) i).trans (hval i a ha)

#print axioms bar_closed_lift_iff
#print axioms correct_given_iff
#print axioms prescribe_unary
end StageData
end HigherReconstruction.HHPrimitive

