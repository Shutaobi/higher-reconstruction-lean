import HigherReconstruction.HHBarStrictZero

/-!
# §4: universal property of a good Postnikov quotient

A homogeneous dg algebra map to any target supported in degrees ≥ c
kills not only all lower weights but their differentials. This proves
unique factorization through the quotient, including its bottom edge.
No splitting, inverse or common system of basis coordinates is assumed.
-/
namespace HigherReconstruction.HHBarMap.DGSide
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u

variable {k A R Q S T X Y : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  {M : Model k A R} {P : DGSide M Q} {U : RightAct k R S}



variable {A' A'' R' R'' Q' Q'' : Type u} [Ring R'] [Algebra k R'] [Ring R''] [Algebra k R'']
  [Ring Q'] [Algebra k Q'] [Ring Q''] [Algebra k Q'']
  {M' : Model k A' R'} {P' : DGSide M' Q'} {M'' : Model k A'' R''} {P'' : DGSide M'' Q''}
  {c b : ℤ}


namespace StrictDG
variable {V : ℤ → Submodule k Q'} {e : Q' →ₗ[k] Q'}
  (F : StrictDG P.weight P.dQ V e) (lower : ∀ i, i < c → V i = ⊥)


include lower in
theorem kill_discard : P.discard c ≤ LinearMap.ker F.alg.toLinearMap := by
  have low : ∀ i, i < c → P.weight i ≤ LinearMap.ker F.alg.toLinearMap := by
    intro i hi x hx
    have h := F.grade hx
    rw [lower i hi,Submodule.mem_bot] at h
    exact h
  apply P.discard_le c low
  intro x hx
  change F.alg (P.dQ x) = 0
  have e : F.alg x = 0 := low (c-1) (by omega) hx
  rw [F.chain,e,map_zero]

include lower in
noncomputable def factorLinear : P.Trunc c →ₗ[k] Q' :=
  P.descend c F.alg.toLinearMap (F.kill_discard lower)

theorem factorLinear_mk (x : Q) :
    F.factorLinear lower (P.projCut c x) = F.alg x := rfl

theorem factorLinear_one : F.factorLinear lower 1 = 1 := by
  rw [← map_one (P.projCut c),factorLinear_mk,map_one]

theorem factorLinear_mul (x y : P.Trunc c) :
    F.factorLinear lower (x*y) = F.factorLinear lower x * F.factorLinear lower y := by
  obtain ⟨x,rfl⟩ := P.projCut_surj c x
  obtain ⟨y,rfl⟩ := P.projCut_surj c y
  rw [← map_mul,factorLinear_mk,factorLinear_mk,factorLinear_mk,map_mul]

include lower in
noncomputable def factorAlg : P.Trunc c →ₐ[k] Q' :=
  AlgHom.ofLinearMap (F.factorLinear lower) (F.factorLinear_one lower) (F.factorLinear_mul lower)

theorem factorAlg_mk (x : Q) : F.factorAlg lower (P.projCut c x) = F.alg x := rfl

include lower in
noncomputable def factor : StrictDG (P.truncW c) (P.truncD c) V e where
  alg := F.factorAlg lower
  grade h := by
    obtain ⟨x,hx,rfl⟩ := P.trunc_repr c h
    rw [factorAlg_mk]
    exact F.grade hx
  chain x := by
    obtain ⟨x,rfl⟩ := P.projCut_surj c x
    rw [P.truncD_mk,factorAlg_mk,factorAlg_mk,F.chain]

theorem factor_mk (x : Q) : (F.factor lower).alg (P.projCut c x) = F.alg x := rfl

theorem factor_square : (P.cutArrow c).thenMap (F.factor lower) = F :=
  StrictDG.ext (F.factor_mk lower)

theorem factor_unique (G : StrictDG (P.truncW c) (P.truncD c) V e)
    (h : (P.cutArrow c).thenMap G = F) : G = F.factor lower := by
  apply StrictDG.ext
  intro z
  obtain ⟨x,rfl⟩ := P.projCut_surj c z
  rw [factor_mk]
  exact congrArg (fun a => a.alg x) h

theorem factor_H (i : ℤ) (x : At.H P.weight P.dQ i) :
    (F.factor lower).onH i (P.cohomologyProjection c i x) = F.onH i x := by
  rw [← cutArrow_H,← thenMap_H,F.factor_square]

theorem factor_H_iff (i : ℤ) (hi : c ≤ i) :
    Function.Bijective ((F.factor lower).onH i) ↔ Function.Bijective (F.onH i) := by
  refine (Function.Bijective.of_comp_iff _ (P.cohomology_bijective c i hi)).symm.trans ?_
  rw [show ((F.factor lower).onH i) ∘ (P.cohomologyProjection c i) = F.onH i
    from funext (F.factor_H lower i)]

theorem no_lower_H (i : ℤ) (hi : V i = ⊥) (e : Q' →ₗ[k] Q') :
    Subsingleton (At.H V e i) := by
  have h (a : At.H V e i) : a = 0 := by
    obtain ⟨y,rfl⟩ := (At.boundaries V e i).mkQ_surjective a
    have z : y.val ∈ V i := y.property.1
    rw [hi,Submodule.mem_bot] at z
    rw [show y = 0 from Subtype.ext z,map_zero]
  exact ⟨fun x y => (h x).trans (h y).symm⟩

theorem factor_quasi_iff :
    (F.factor lower).QuasiIso ↔ ∀ i, c ≤ i → Function.Bijective (F.onH i) := by
  constructor
  · exact fun h i hi => (F.factor_H_iff lower i hi).mp (h i)
  · intro h i
    rcases le_or_gt c i with hi|hi
    · exact (F.factor_H_iff lower i hi).mpr (h i hi)
    letI := P.cohomology_below c i hi
    letI := no_lower_H i (lower i hi) e
    exact ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨0,Subsingleton.elim _ _⟩⟩

#print axioms kill_discard
#print axioms factor
#print axioms factor_unique
#print axioms factor_quasi_iff
end StrictDG
end HigherReconstruction.HHBarMap.DGSide


