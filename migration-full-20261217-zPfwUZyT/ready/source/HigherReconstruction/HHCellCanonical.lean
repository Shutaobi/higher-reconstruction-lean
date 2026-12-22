import HigherReconstruction.HHCellLayerActions
import HigherReconstruction.HHPrimitiveLater

/-!
# §4: actual critical and subsequent lifts from dg data

Neither lifting theorem assumes any actions or module structures on
minimal layers, any finite-generation premise on them, nor matrix
finiteness. Their top maps are computed by the Taylor arrays in the
actual retained-letter truncations. In the critical case we retain
the manuscript's equality of ranks and both upper bounds.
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

namespace Cut

theorem minUnary (m : ∀ a, M.m [a] = 0) : M.d₁ = 0 := by
  apply Finsupp.lhom_ext
  intro a c
  change (Finsupp.linearCombination k (fun a : A => M.m [a])) (Finsupp.single a c) = 0
  rw [Finsupp.linearCombination_single, m, smul_zero]

variable {Q Q' J J' : Type u} [Ring Q] [Algebra k Q] [Ring Q'] [Algebra k Q']
  {U : Model k J R} {U' : Model k J' R}
  {P : DGSide U Q} {P' : DGSide U' Q'} (L : Resolutions P) (L' : Resolutions P')
  (t : Transition M U) (t' : Transition N U')
  (qi : Function.Bijective (Unary.onH (M.d₁_unary U t.amap)))
  (qi' : Function.Bijective (Unary.onH (N.d₁_unary U' t'.amap)))
variable (l : LowerArrow M N q) (g : LowerArrow N M q)
  (m : ∀ a, M.m [a] = 0) (n : ∀ b, N.m [b] = 0)
  (deep : q ≤ -2) (e : l.f [] = 0) (e' : g.f [] = 0)
  (inv : l.Retracts g) (inv' : g.Retracts l)
variable (coords : Function.Bijective M.zeroCoordinates)
  (coords' : Function.Bijective N.zeroCoordinates)
  (fg : ∀ i : ℤ, i < 0 → Module.Finite R
    ((HHSemi.presents_minimal P t (minUnary m) qi coords).Graded i))
  (fg' : ∀ i : ℤ, i < 0 → Module.Finite R
    ((HHSemi.presents_minimal P' t' (minUnary n) qi' coords').Graded i))

section Critical
variable (bound : ∀ i j, -q < j → Subsingleton (pairExt L i j))
  (bound' : ∀ i j, -q < j → Subsingleton (pairExt L' i j))
  (matrix : ∀ i, Module.finrank k (pairLinear L' i (-q)) =
    Module.finrank k (pairLinear L i (-q)))
  (eig : EigenInput k)
variable {ι : Type u} (V : ι → Type u)
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, Module (Env k R) (V i)]
  [∀ i, IsScalarTower k (Env k R) (V i)]
  [∀ i, FiniteDimensional k (V i)] [∀ i, IsSimpleModule (Env k R) (V i)]
variable {Z : Type u} [CommRing Z] [Algebra k Z] [Algebra Z R] [IsScalarTower k Z R]
  [IsNoetherianRing Z] [Module.Finite Z R] (I : Ideal Z)
  [IsAdicComplete I Z] (hI : I ≤ Ideal.jacobson ⊥)
  (residue : Function.Surjective (algebraMap k (Z ⧸ I)))
  [Fintype ι]
  (distinct : ∀ i j, i ≠ j → ¬ Nonempty (V i ≃ₗ[Env k R] V j))
  (covers : ∀ (Y : Type u) [AddCommGroup Y] [Module k Y] [Module (Env k R) Y]
    [IsScalarTower k (Env k R) Y] [FiniteDimensional k Y] [IsSimpleModule (Env k R) Y],
    ∃ i, Nonempty (Y ≃ₗ[Env k R] V i))


set_option maxHeartbeats 1400000 in
include qi qi' m n deep e e' inv inv' coords coords' fg fg' matrix eig bound bound'
  hI residue distinct covers in
theorem critical_from_dg :
    ∃ (F : Lift l (by omega)) (G : Lift g (by omega)),
      Function.Bijective (topUnary q F.property.grade) ∧
      Function.Bijective (topUnary q G.property.grade) := by
  let hP := HHSemi.presents_minimal P t (minUnary m) qi coords
  let hP' := HHSemi.presents_minimal P' t' (minUnary n) qi' coords'
  letI := Layer.envModule P t (minUnary m) q hP qi
  letI := Layer.envTower P t (minUnary m) qi q hP
  letI := Layer.envModule P' t' (minUnary n) q hP' qi'
  letI := Layer.envTower P' t' (minUnary n) qi' q hP'
  have aM := Layer.source P t (minUnary m) qi q hP coords
  have aN := Layer.source P' t' (minUnary n) qi' q hP' coords'
  have fm := Layer.top_finite P t (minUnary m) qi aM hP deep fg
  have fn := Layer.top_finite P' t' (minUnary n) qi' aN hP' deep fg'
  letI := IsNoetherianRing.of_finite Z R
  letI := finite_pairLinear L hP fg (-q)
  letI := finite_pairLinear L' hP' fg' (-q)
  exact critical L L' t t' qi qi' l g m n deep e e' inv inv' aM aN fm fn
    bound bound' matrix eig V I hI residue distinct covers

end Critical

section Subsequent
variable {Z : Type u} [CommRing Z] [Algebra k Z] [Algebra Z R] [IsScalarTower k Z R]
  [IsNoetherianRing Z] [Module.Finite Z R] (I : Ideal Z)
  [IsAdicComplete I Z] (hI : I ≤ Ideal.jacobson ⊥)
  (residue : Function.Surjective (algebraMap k (Z ⧸ I)))
  (eig : EigenInput k) (cutoff : ℤ) (high : cutoff < -q)
  (bound : ∀ i j, cutoff < j → Subsingleton (pairExt L i j))
  (bound' : ∀ i j, cutoff < j → Subsingleton (pairExt L' i j))


set_option maxHeartbeats 1400000 in
include qi qi' m n deep e e' inv inv' coords coords' fg fg' high eig bound bound' hI residue in
theorem later_from_dg :
    ∃ (F : Lift l (by omega)) (G : Lift g (by omega)),
      Function.Bijective (topUnary q F.property.grade) ∧
      Function.Bijective (topUnary q G.property.grade) := by
  let hP := HHSemi.presents_minimal P t (minUnary m) qi coords
  let hP' := HHSemi.presents_minimal P' t' (minUnary n) qi' coords'
  letI := Layer.envModule P t (minUnary m) q hP qi
  letI := Layer.envTower P t (minUnary m) qi q hP
  letI := Layer.envModule P' t' (minUnary n) q hP' qi'
  letI := Layer.envTower P' t' (minUnary n) qi' q hP'
  have aM := Layer.source P t (minUnary m) qi q hP coords
  have aN := Layer.source P' t' (minUnary n) qi' q hP' coords'
  have fm := Layer.top_finite P t (minUnary m) qi aM hP deep fg
  have fn := Layer.top_finite P' t' (minUnary n) qi' aN hP' deep fg'
  exact later L L' t t' qi qi' l g m n deep e e' inv inv' aM aN fm fn
    I hI residue eig cutoff high bound bound'
end Subsequent

end Cut
end HigherReconstruction.HHPrimitive
