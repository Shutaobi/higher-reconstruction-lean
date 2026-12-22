import HigherReconstruction.HHBarStrictCut

/-!
# §4: preservation and exact detection of dg quasi-isomorphisms

For each strict map f, Pᵣ(f) is a quasi-isomorphism precisely if f
is an isomorphism on the retained cohomology groups. The quantifier
order in the final theorem is essential: it concerns all truncations
of one and the same map f, not unrelated choices at every stage.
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
variable (F : StrictDG P.weight P.dQ P'.weight P'.dQ)
  (G : StrictDG P'.weight P'.dQ P''.weight P''.dQ) (c)


theorem project_H (i : ℤ) (x : At.H P.weight P.dQ i) :
    (F.project c).onH i (P.cohomologyProjection c i x) =
      P'.cohomologyProjection c i (F.onH i x) := by
  rw [← cutArrow_H,← cutArrow_H,← thenMap_H,F.project_square,thenMap_H]

theorem project_H_iff (i : ℤ) (hi : c ≤ i) :
    Function.Bijective ((F.project c).onH i) ↔ Function.Bijective (F.onH i) := by
  refine (Function.Bijective.of_comp_iff _ (P.cohomology_bijective c i hi)).symm.trans ?_
  rw [show ((F.project c).onH i) ∘ (P.cohomologyProjection c i) =
    (P'.cohomologyProjection c i) ∘ (F.onH i) from funext (F.project_H c i)]
  exact Function.Bijective.of_comp_iff' (P'.cohomology_bijective c i hi) _

theorem project_quasi_iff :
    (F.project c).QuasiIso ↔ ∀ i, c ≤ i → Function.Bijective (F.onH i) := by
  constructor
  · exact fun hf i hi => (F.project_H_iff c i hi).mp (hf i)
  · intro hf i
    rcases le_or_gt c i with hi|hi
    · exact (F.project_H_iff c i hi).mpr (hf i hi)
    letI := P.cohomology_below c i hi
    letI := P'.cohomology_below c i hi
    exact ⟨fun _ _ _ => Subsingleton.elim _ _,fun y => ⟨0,Subsingleton.elim _ _⟩⟩

theorem project_quasi (hf : F.QuasiIso) : (F.project c).QuasiIso :=
  (F.project_quasi_iff c).mpr (fun i _ => hf i)

theorem quasi_iff_postnikov : F.QuasiIso ↔ ∀ r : ℕ, (F.project (-(r:ℤ))).QuasiIso := by
  constructor
  · exact fun hf r => F.project_quasi _ hf
  · intro h i
    exact (F.project_quasi_iff _).mp (h i.natAbs) i (by omega)

variable {c}

theorem project_H_stage (h : c ≤ b) (i : ℤ)
    (x : At.H (P.truncW c) (P.truncD c) i) :
    P'.cohomologyMap h i ((F.project c).onH i x) =
      (F.project b).onH i (P.cohomologyMap h i x) := by
  rw [← stepArrow_H,← stepArrow_H,← thenMap_H,F.project_stage h,thenMap_H]

#print axioms project_H
#print axioms project_quasi_iff
#print axioms quasi_iff_postnikov
#print axioms project_H_stage
end StrictDG
end HigherReconstruction.HHBarMap.DGSide


