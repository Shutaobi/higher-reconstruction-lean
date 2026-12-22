import HigherReconstruction.HHPrimitiveBoth
import HigherReconstruction.HHPrimitiveStageView

/-!
# §4: the critical step for two full models and one pair of lower arrays

In particular the reverse diagram, two stage projections, their action
identifications and four lower inverse equations are constructed here,
not additional data in the theorem statement.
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

abbrev Lift (l : LowerArrow M N q) (h : q ≤ -1) :=
  StrictLifts M.g (grade N.g q) q M.u M.m (ops N q) (push N.g q l.f) (unit N h)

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
  [Module (Env k R) (Top k M.g q)] [IsScalarTower k (Env k R) (Top k M.g q)]
  [Module (Env k R) (Top k N.g q)] [IsScalarTower k (Env k R) (Top k N.g q)]
  (aM : SourceActions M q) (aN : SourceActions N q)
  (fm : letI := leftModule k R (Top k M.g q); Module.Finite R (Top k M.g q))
  (fn : letI := leftModule k R (Top k N.g q); Module.Finite R (Top k N.g q))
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

set_option maxHeartbeats 1100000 in
include qi qi' m n deep aM aN e e' inv inv' fm fn matrix eig bound bound'
  hI residue distinct covers in
theorem critical :
    ∃ (F : Lift l (by omega)) (G : Lift g (by omega)),
      Function.Bijective (topUnary q F.property.grade) ∧
      Function.Bijective (topUnary q G.property.grade) := by
  have h : q ≤ -1 := by omega
  let s := data l m n h deep e
  let r := data g n m h deep e'
  letI := transfer (top M m h) R
  letI := transfer_tower (R := R) (top M m h)
  letI := transfer (top N n h) R
  letI := transfer_tower (R := R) (top N n h)
  obtain ⟨F,G,hF,hG⟩ := s.both_from_Q L L' t t' qi qi' (target l n h).id0
    aM (source N n h aN) (domain g n h) (target_domain l g n h inv) (domain_target l g n h inv')
    (window N n h) fm r (target g m h).id0 aN (source M m h aM)
    (domain l m h) (target_domain g l m h inv') (domain_target g l m h inv)
    (window M m h) fn bound bound' matrix eig V I hI residue distinct covers
  exact ⟨F,G,hF,hG⟩

#print axioms critical
end Cut
end HigherReconstruction.HHPrimitive

