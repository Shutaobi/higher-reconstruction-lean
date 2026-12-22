import D5ActualFunctionalFiniteSourceSectionReconstruct

/-! Read sections of the literal finite evaluation source via its
canonical projections. Both inverse identities are on that source,
not on a chosen replacement product of sheaves. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped BigOperators
attribute [local instance] Abelian.hasFiniteBiproducts
universe u
variable {X : Scheme.{u}} {T : X.Modules} {r : ℕ}

theorem nativeActualFunctionalFiniteSource_projection_section (W : X.Opens)
    (v : Fin r → chartSections W T) (i : Fin r) :
    (nativeActualFunctionalFiniteSourceProjection T i).val.app (op W)
      (nativeActualFunctionalFiniteSourceSection W v) = v i := by
  let B := nativeActualFunctionalFiniteSource T r
  let p : B ⟶ T := nativeActualFunctionalFiniteSourceProjection T i
  let q : chartSections W B →ₗ[chartRing W] chartSections W T := (p.val.app (op W)).hom
  let j (k : Fin r) : T ⟶ B := nativeActualFunctionalFiniteSourceInclusion T k
  let x (k : Fin r) : chartSections W B := (j k).val.app (op W) (v k)
  change q (∑ k : Fin r, x k) = v i
  rw [map_sum]
  calc
    _ = ∑ k : Fin r, if k = i then v k else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : k = i
      · subst k
        rw [if_pos rfl]
        exact congrArg (fun f : T ⟶ T => f.val.app (op W) (v i))
          (biproduct.ι_π_self (fun _ : Fin r => T) i)
      · rw [if_neg h]
        exact congrArg (fun f : T ⟶ T => f.val.app (op W) (v k))
          (biproduct.ι_π_ne (fun _ : Fin r => T) h)
    _ = _ := by simp

def nativeActualFunctionalFiniteSourceSectionEquiv (W : X.Opens) :
    chartSections W (nativeActualFunctionalFiniteSource T r) ≃ₗ[chartRing W]
      (Fin r → chartSections W T) := by
  let B := nativeActualFunctionalFiniteSource T r
  let f : chartSections W B →ₗ[chartRing W] (Fin r → chartSections W T) :=
    LinearMap.pi (fun i => ((nativeActualFunctionalFiniteSourceProjection T i).val.app (op W)).hom)
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    calc
      x = nativeActualFunctionalFiniteSourceSection W (f x) :=
        (nativeActualFunctionalFiniteSourceSection_reconstruct W x).symm
      _ = nativeActualFunctionalFiniteSourceSection W (f y) :=
        congrArg (nativeActualFunctionalFiniteSourceSection W) h
      _ = y := nativeActualFunctionalFiniteSourceSection_reconstruct W y
  · intro v
    exact ⟨nativeActualFunctionalFiniteSourceSection W v,
      funext (nativeActualFunctionalFiniteSource_projection_section W v)⟩

theorem nativeActualFunctionalFiniteSourceSectionEquiv_apply (W : X.Opens)
    (x : chartSections W (nativeActualFunctionalFiniteSource T r)) (i : Fin r) :
    nativeActualFunctionalFiniteSourceSectionEquiv W x i =
      (nativeActualFunctionalFiniteSourceProjection T i).val.app (op W) x :=
  rfl

#print axioms nativeActualFunctionalFiniteSource_projection_section
#print axioms nativeActualFunctionalFiniteSourceSectionEquiv
#print axioms nativeActualFunctionalFiniteSourceSectionEquiv_apply
end HigherReconstruction.D5ActualAffine
end
