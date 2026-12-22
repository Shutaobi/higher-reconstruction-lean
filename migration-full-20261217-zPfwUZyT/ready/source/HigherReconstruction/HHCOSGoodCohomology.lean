import HigherReconstruction.HHCOSGood

/-!
# The true boundary quotient, including the new bottom degree

As in HHBarCutCohomology, a cycle at the edge has an actual cycle
representative, and equality of images is tested against boundaries
in the original algebra. No finite-dimensional or bounded hypothesis.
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


theorem reflects_d {i : ℤ} (hi : c ≤ i) {x : P.D.T} (hx : x ∈ P.D.W i)
    (e : P.truncD c (P.projCut c x) = 0) : P.D.d x = 0 :=
  (P.projCut_above c (by omega : c < i+1) (P.D.valid.shift hx)).mp e

theorem reflects_boundaries {i : ℤ} (hi : c ≤ i) {x : P.D.T} (hx : x ∈ P.D.W i)
    {y : P.Trunc c} (hy : y ∈ P.truncW c (i-1)) (e : P.truncD c y = P.projCut c x) :
    ∃ z ∈ P.D.W (i-1), P.D.d z = x := by
  obtain ⟨v,hv,rfl⟩ := P.trunc_repr c hy
  have z : P.projCut c (x - P.D.d v) = 0 := by
    rw [map_sub,← P.truncD_mk,e,sub_self]
  have hd := P.D.valid.shift hv
  rw [Int.sub_add_cancel] at hd
  have h := Submodule.sub_mem _ hx hd
  rcases lt_or_eq_of_le hi with gt|rfl
  · exact ⟨v,hv,(sub_eq_zero.mp ((P.projCut_above c gt h).mp z)).symm⟩
  · obtain ⟨u,hu,eu⟩ := (P.projCut_at _ h).mp z
    exact ⟨u+v,Submodule.add_mem _ hu hv,by rw [map_add,eu,sub_add_cancel]⟩

theorem cohomology_bijective (i : ℤ) (hi : c ≤ i) :
    Function.Bijective ((P.projection c).onH i) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro a
    induction a using Submodule.Quotient.induction_on with
    | _ x =>
      change (P.projection c).onH i ((At.boundaries P.D.W P.D.d i).mkQ x) = 0 →
        (At.boundaries P.D.W P.D.d i).mkQ x = 0
      rw [StrictDG.onH_mk,At.zero_iff,At.zero_iff]
      rintro ⟨y,hy,e⟩
      exact P.reflects_boundaries c hi x.property.1 hy e
  · intro b
    induction b using Submodule.Quotient.induction_on with
    | _ y =>
      obtain ⟨x,hx,e⟩ := P.trunc_repr c y.property.1
      have h : P.truncD c (P.projCut c x) = 0 := e.symm ▸ (show P.truncD c y.val = 0 from y.property.2)
      let u : At.cycles P.D.W P.D.d i := ⟨x,hx,P.reflects_d c hi hx h⟩
      refine ⟨(At.boundaries P.D.W P.D.d i).mkQ u,?_⟩
      rw [StrictDG.onH_mk]
      exact congrArg (At.boundaries (P.truncW c) (P.truncD c) i).mkQ (Subtype.ext e :
        (P.projection c).cycles i u = y)

def cohomologyCut (i : ℤ) (hi : c ≤ i) :
    At.H P.D.W P.D.d i ≃ₗ[k] At.H (P.truncW c) (P.truncD c) i :=
  LinearEquiv.ofBijective _ (P.cohomology_bijective c i hi)


theorem cohomology_below (i : ℤ) (hi : i < c) : Subsingleton (H (P.good c) i) :=
  (P.good c).H_zero_of_weight (P.trunc_below c hi)

end Negative

end HigherReconstruction.HHPrimitive.COS
