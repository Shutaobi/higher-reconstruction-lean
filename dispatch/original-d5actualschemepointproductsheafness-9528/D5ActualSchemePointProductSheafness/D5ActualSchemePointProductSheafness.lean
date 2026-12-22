import D5ActualSchemePointProductPresheaf
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! Pointwise gluing for the product of skyscraper coefficients
on the actual scheme opens. Compatibility verifies equality at
each actual point of an overlap; no topological separation is
needed for that point. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

theorem nativeActualSchemePointProductPresheaf_isSheaf (A : X → AddCommGrpCat.{u}) :
    TopCat.Presheaf.IsSheaf (nativeActualSchemePointProductPresheaf A) := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro I U a compatible
  let F := nativeActualSchemePointProductPresheaf A
  let W : X.Opens := ⨆ i, U i
  let inc (i : I) : U i ⟶ W := homOfLE (le_iSup U i)
  have local_eq (i j : I) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) :
      (a i : NativeActualSchemePointProductSections A (U i)) ⟨x, hi⟩ =
        (a j : NativeActualSchemePointProductSections A (U j)) ⟨x, hj⟩ := by
    let V := U i ⊓ U j
    let p : {y : X // y ∈ V} := ⟨x, ⟨hi, hj⟩⟩
    exact congrArg (fun z : NativeActualSchemePointProductSections A V => z p) (compatible i j)
  let hit (x : {x : X // x ∈ W}) : ∃ i, x.val ∈ U i :=
    TopologicalSpace.Opens.mem_iSup.mp x.property
  let z : NativeActualSchemePointProductSections A W :=
    fun x => (a (hit x).choose : NativeActualSchemePointProductSections A (U (hit x).choose))
      ⟨x.val, (hit x).choose_spec⟩
  have read (x : {x : X // x ∈ W}) (i : I) (hi : x.val ∈ U i) :
      z x = (a i : NativeActualSchemePointProductSections A (U i)) ⟨x.val, hi⟩ :=
    local_eq (hit x).choose i x.val (hit x).choose_spec hi
  change ∃! z : F.obj (op W), ∀ i, F.map (inc i).op z = a i
  refine ⟨z, ?_, ?_⟩
  · intro i
    funext x
    exact read ⟨x.val, (le_iSup U i) x.property⟩ i x.property
  · intro y h
    funext x
    obtain ⟨i, hi⟩ := hit x
    have hx : y x = (a i : NativeActualSchemePointProductSections A (U i)) ⟨x.val, hi⟩ :=
      congrArg (fun s : NativeActualSchemePointProductSections A (U i) => s ⟨x.val, hi⟩) (h i)
    exact hx.trans (read x i hi).symm

#print axioms nativeActualSchemePointProductPresheaf_isSheaf
end HigherReconstruction.D5ActualAffine
end
