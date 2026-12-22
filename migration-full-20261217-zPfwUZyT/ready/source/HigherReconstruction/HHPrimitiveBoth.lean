import HigherReconstruction.HHPrimitiveCorrect
import HigherReconstruction.HHPrimitiveWindowTop

/-!
# §4: both corrected critical maps are isomorphisms on the critical layer

Both corrections are run independently, on M→N=P_n E and E→T=P_n M.
The projection identifies each truncated critical layer with its full
counterpart. The corrected maps need not be inverse to each other:
the two composites are surjective endomorphisms of finite modules
over the central noetherian ring, hence are injective.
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
variable {H : Type u} {T : Model k H R} {u : Arrays k C H}
  (r : StageData E T.g q T.m u T.u) (id0' : E.UnaryOnH0 T u)
  [Module (Env k R) (Top k E.g q)] [IsScalarTower k (Env k R) (Top k E.g q)]
  [Module (Env k R) (Top k T.g q)] [IsScalarTower k (Env k R) (Top k T.g q)]
  (aE : SourceActions E q) (aT : SourceActions T q)
  (j : LowerArrow T E q) (ret : (r.arrow id0').Retracts j)
  (ret' : j.Retracts (r.arrow id0')) (v : Window M T q)
  (fe : letI := leftModule k R (Top k E.g q); Module.Finite R (Top k E.g q))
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
variable {Z : Type u} [CommRing Z] [Algebra k Z] [Algebra Z R] [IsScalarTower k Z R]
  [IsNoetherianRing Z] [Module.Finite Z R] (I : Ideal Z)
  [IsAdicComplete I Z] (hI : I ≤ Ideal.jacobson ⊥)
  (residue : Function.Surjective (algebraMap k (Z ⧸ I)))
  [Fintype ι]
  (distinct : ∀ i j, i ≠ j → ¬ Nonempty (V i ≃ₗ[Env k R] V j))
  (covers : ∀ (Y : Type u) [AddCommGroup Y] [Module k Y] [Module (Env k R) Y]
    [IsScalarTower k (Env k R) Y] [FiniteDimensional k Y] [IsSimpleModule (Env k R) Y],
    ∃ i, Nonempty (Y ≃ₗ[Env k R] V i))

set_option maxHeartbeats 700000 in
include qi qi' a₁ aN inv inv' w fm fe aE aT ret ret' v matrix eig bound bound'
  hI residue distinct covers in
theorem both_from_Q :
    ∃ (F : StrictLifts M.g N.g q M.u M.m N.m f N.u)
      (G : StrictLifts E.g T.g q E.u E.m T.m u T.u),
      Function.Bijective (s.layerMap a₁ (s.pulled id0 aN) F) ∧
      Function.Bijective (r.layerMap aE (r.pulled id0' aT) G) := by
  let e := w.topEquiv aE aN r.minimal s.unit'.unary_zero s.deep
  let d := v.topEquiv a₁ aT s.minimal r.unit'.unary_zero r.deep
  obtain ⟨F,hF⟩ := s.correct_from_Q L L' t t' qi qi' id0 a₁ aN g inv inv' w fm
    (finite_transfer fe e) r.minimal_d₁ bound bound' matrix eig V I hI residue distinct covers
  obtain ⟨G,hG⟩ := r.correct_from_Q L' L t' t qi' qi id0' aE aT j ret ret' v fe
    (finite_transfer fm d) s.minimal_d₁ bound' bound (fun i => (matrix i).symm)
    eig V I hI residue distinct covers
  let x := s.layerMap a₁ (s.pulled id0 aN) F
  let y := r.layerMap aE (r.pulled id0' aT) G
  refine ⟨F,G,?_,?_⟩
  · let back := d.symm.toLinearMap.comp (y.comp e.symm.toLinearMap)
    exact opposite_surjections Z fm x back hF (d.symm.surjective.comp (hG.comp e.symm.surjective))
  · let back := e.symm.toLinearMap.comp (x.comp d.symm.toLinearMap)
    exact opposite_surjections Z fe y back hG (e.symm.surjective.comp (hF.comp d.symm.surjective))

#print axioms both_from_Q
end StageData
end HigherReconstruction.HHPrimitive

