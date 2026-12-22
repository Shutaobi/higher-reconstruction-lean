import HigherReconstruction.HHPrimitivePairRank

/-!
# §4: corrected surjective strict lift from the independent Ext matrix

No initial lift, multiplicity equality, comparison of quotient images,
or surjectivity statement is supplied. The right and left actions via
f are deduced after identifying H⁰ via the given algebra transport.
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


private theorem H0_ext (N : Model k B R) (z : Letters k B)
    (hz : ∀ b ∈ z.support, N.g b = -1) (L H : Letters k B →ₗ[k] X)
    (test : ∀ b, N.g b = -1 → L (Finsupp.single b 1) = H (Finsupp.single b 1)) :
    L z = H z := by
  have e := top_ext (q := -1) (L.comp (out k N.g (-1))) (H.comp (out k N.g (-1)))
    (fun b hb => test b hb)
  exact LinearMap.congr_fun e ⟨z,(Finsupp.mem_supported k _).mpr hz⟩

theorem pull_actions {f : Arrays k A B} [Module (Env k R) (Top k N.g q)]
    [IsScalarTower k (Env k R) (Top k N.g q)]
    (gf : Graded M.g N.g f) (id0 : M.UnaryOnH0 N f) (aN : SourceActions N q) :
    PulledActions (h := N.g) (q := q) M N.m f := by
  have wt : ∀ a, M.g a = -1 → ∀ b ∈ (f [a]).support, N.g b = -1 := by
    intro a ha b hb
    simpa [degree,ha] using gf [a] (by simp) b hb
  constructor
  · intro a ha x
    rw [← id0 a ha]
    exact H0_ext N _ (wt a ha) ((targetPair N.g N.m).flip (out k N.g q x))
      ((out k N.g q).comp (((actions k R (Top k N.g q)).left.flip x).comp N.proj))
      (fun b hb => aN.left b hb x)
  · intro a ha x
    rw [← id0 a ha]
    exact H0_ext N _ (wt a ha) (targetPair N.g N.m (out k N.g q x))
      ((out k N.g q).comp (((actions k R (Top k N.g q)).right.flip x).comp N.proj))
      (fun b hb => aN.right b hb x)

namespace StageData
variable {Q Q' J J' C : Type u} [Ring Q] [Algebra k Q] [Ring Q'] [Algebra k Q']
  {U : Model k J R} {U' : Model k J' R} {E : Model k C R}
  {P : DGSide U Q} {P' : DGSide U' Q'} (L : Resolutions P) (L' : Resolutions P')
  (t : Transition M U) (t' : Transition E U')
  (qi : Function.Bijective (Unary.onH (M.d₁_unary U t.amap)))
  (qi' : Function.Bijective (Unary.onH (E.d₁_unary U' t'.amap)))
variable {f : Arrays k A B} (s : StageData M N.g q N.m f N.u)
  (id0 : M.UnaryOnH0 N f)
  [Module (Env k R) (Top k M.g q)] [IsScalarTower k (Env k R) (Top k M.g q)]
  [Module (Env k R) (Top k N.g q)] [IsScalarTower k (Env k R) (Top k N.g q)]
  (a₁ : SourceActions M q) (aN : SourceActions N q)
  (g : LowerArrow N M q) (inv : (s.arrow id0).Retracts g)
  (inv' : g.Retracts (s.arrow id0)) (w : Window E N q)
  (fm : letI := leftModule k R (Top k M.g q); Module.Finite R (Top k M.g q))
  (fn : letI := leftModule k R (Top k N.g q); Module.Finite R (Top k N.g q))
  (minE : E.d₁ = 0)

omit [Module (Env k R) (Top k M.g q)] [IsScalarTower k (Env k R) (Top k M.g q)] in
include s id0 aN in
theorem pulled : PulledActions (h := N.g) (q := q) M N.m f :=
  pull_actions s.gf id0 aN

variable (bound : ∀ i j, -q < j → Subsingleton (pairExt L i j))
  (bound' : ∀ i j, -q < j → Subsingleton (pairExt L' i j))
  [∀ i, FiniteDimensional k (pairLinear L i (-q))]
  [∀ i, FiniteDimensional k (pairLinear L' i (-q))]
  (matrix : ∀ i, Module.finrank k (pairLinear L' i (-q)) =
    Module.finrank k (pairLinear L i (-q)))
  (eig : EigenInput k)
variable {ι : Type u} (V : ι → Type u)
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, Module (Env k R) (V i)]
  [∀ i, IsScalarTower k (Env k R) (V i)]
  [∀ i, FiniteDimensional k (V i)] [∀ i, IsSimpleModule (Env k R) (V i)]

include qi qi' a₁ aN inv inv' w fm fn minE matrix eig bound bound' in
theorem same_of_matrix : SameMultiplicity (M := M) (h := N.g) (q := q) V := by
  intro i
  obtain ⟨a⟩ := simple_as_Hom k R (V i) eig
  exact (s.pair_iff L L' t t' qi qi' id0 a₁ aN g inv inv' w fm fn minE a
    (bound _ _ (by omega)) (bound' _ _ (by omega))).mpr (matrix _)

variable {Z : Type u} [CommRing Z] [Algebra k Z] [Algebra Z R] [IsScalarTower k Z R]
  [IsNoetherianRing Z] [Module.Finite Z R] (I : Ideal Z)
  [IsAdicComplete I Z] (hI : I ≤ Ideal.jacobson ⊥)
  (residue : Function.Surjective (algebraMap k (Z ⧸ I)))
  [Fintype ι]
  (distinct : ∀ i j, i ≠ j → ¬ Nonempty (V i ≃ₗ[Env k R] V j))
  (covers : ∀ (Y : Type u) [AddCommGroup Y] [Module k Y] [Module (Env k R) Y]
    [IsScalarTower k (Env k R) Y] [FiniteDimensional k Y] [IsSimpleModule (Env k R) Y],
    ∃ i, Nonempty (Y ≃ₗ[Env k R] V i))

include qi qi' a₁ aN inv inv' w fm fn minE matrix eig bound bound' hI residue distinct covers in
theorem correct_from_Q :
    ∃ c : StrictLifts M.g N.g q M.u M.m N.m f N.u,
      Function.Surjective (s.layerMap a₁ (s.pulled id0 aN) c) := by
  let a₂ := s.pulled id0 aN
  obtain ⟨c,hc,_,_,_⟩ := s.resolved_lift L a₂ I hI residue fn eig t qi
    (-q) (by omega) bound
  let F : StrictLifts M.g N.g q M.u M.m N.m f N.u := ⟨c,hc⟩
  have dim := s.same_of_matrix L L' t t' qi qi' id0 a₁ aN g inv inv' w fm fn minE
    bound bound' matrix eig V
  have mod := s.modulo_all id0 F a₁ a₂ aN g inv inv' w V
    (resolved_comparison L' eig t' minE qi' (-q)) (fun i => bound' i _ (by omega))
  exact s.correct_surjective a₁ a₂ F fn fm dim mod I hI residue eig distinct covers
    (resolved_comparison L eig t s.minimal_d₁ qi (-q)) (fun i => bound i _ (by omega))

#print axioms pulled
#print axioms same_of_matrix
#print axioms correct_from_Q
end StageData
end HigherReconstruction.HHPrimitive

