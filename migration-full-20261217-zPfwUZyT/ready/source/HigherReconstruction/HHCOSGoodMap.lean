import HigherReconstruction.HHCOSGoodCohomology

/-!
# Mapping into a dg algebra supported above the cutoff

An arbitrary strict map to a target with no terms below c annihilates
the good ideal, including its boundary summand in degree c. Its unique
strict factor is a quasi-isomorphism exactly when it is an isomorphism
on the retained cohomology groups.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open DGSide

universe u
variable {k : Type u} [Field k] {X Y Z : AlgebraDG k}


namespace Negative
variable (P : Negative k) (c : ℤ)
  (F : StrictDG P.D.W P.D.d Y.W Y.d) (lo : ∀ i, i < c → Y.W i = ⊥)

include lo in
theorem kills : P.discard c ≤ LinearMap.ker F.alg.toLinearMap := by
  apply P.discard_le c
  · intro i h x hx
    have e := F.grade hx
    rwa [lo i h,Submodule.mem_bot] at e
  · intro x hx
    have e := F.grade hx
    rw [lo _ (by omega),Submodule.mem_bot] at e
    change F.alg (P.D.d x) = 0
    rw [F.chain,e,map_zero]

def linear (lo : ∀ i, i < c → Y.W i = ⊥) : P.Trunc c →ₗ[k] Y.T :=
  P.descend c F.alg.toLinearMap (P.kills c F lo)

theorem linear_mk (x : P.D.T) : P.linear c F lo (P.projCut c x) = F.alg x := rfl

def alg (lo : ∀ i, i < c → Y.W i = ⊥) : P.Trunc c →ₐ[k] Y.T :=
  AlgHom.ofLinearMap (P.linear c F lo)
    (by rw [← map_one (P.projCut c),linear_mk,map_one]) (by
      intro x y
      obtain ⟨x,rfl⟩ := P.projCut_surj c x
      obtain ⟨y,rfl⟩ := P.projCut_surj c y
      rw [← map_mul,linear_mk,linear_mk,linear_mk,map_mul])

theorem alg_mk (x : P.D.T) : P.alg c F lo (P.projCut c x) = F.alg x := rfl

def factor (lo : ∀ i, i < c → Y.W i = ⊥) :
    StrictDG (P.good c).W (P.good c).d Y.W Y.d where
  alg := P.alg c F lo
  grade := by
    intro i x hx
    obtain ⟨a,h,rfl⟩ := P.trunc_repr c hx
    exact F.grade h
  chain x := by
    obtain ⟨a,rfl⟩ := P.projCut_surj c x
    exact F.chain a

theorem factor_square : (P.projection c).thenMap (P.factor c F lo) = F :=
  StrictDG.ext fun _ => rfl

theorem factor_unique (G : StrictDG (P.good c).W (P.good c).d Y.W Y.d)
    (e : (P.projection c).thenMap G = F) : G = P.factor c F lo := by
  apply StrictDG.ext
  intro x
  obtain ⟨a,rfl⟩ := P.projCut_surj c x
  exact congrArg (fun g => g.alg a) e

theorem factor_H (i : ℤ) (x : H P.D i) :
    (P.factor c F lo).onH i ((P.projection c).onH i x) = F.onH i x := by
  rw [← StrictDG.thenMap_H,factor_square]

theorem factor_quasi : (P.factor c F lo).QuasiIso ↔
    ∀ i, c ≤ i → Function.Bijective (F.onH i) := by
  have e (i : ℤ) :
      ⇑((P.factor c F lo).onH i) ∘ ⇑((P.projection c).onH i) = F.onH i :=
    funext (P.factor_H c F lo i)
  constructor
  · intro h i hi
    rw [← e]
    exact (h i).comp (P.cohomology_bijective c i hi)
  · intro h i
    rcases le_or_gt c i with hi|hi
    · apply (Function.Bijective.of_comp_iff _ (P.cohomology_bijective c i hi)).mp
      rw [e]
      exact h i hi
    · exact bijective_subsingleton _ (P.cohomology_below c i hi) (Y.H_zero_of_weight (lo i hi))

end Negative

end HigherReconstruction.HHPrimitive.COS
