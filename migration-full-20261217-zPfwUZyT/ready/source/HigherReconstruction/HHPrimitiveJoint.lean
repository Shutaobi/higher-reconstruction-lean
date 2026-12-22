import HigherReconstruction.HHPrimitiveSchur

/-!
# §4: simultaneous projection to all simple summands

The index set represents distinct isomorphism classes. Individual
multiplicities are separate, and it is the projections in *one* such
block that have to be independent. Joint surjectivity is derived,
not assumed. A diagonal regression records why distinctness matters.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive
open Module
universe u
variable {k B V S T : Type u} [Field k] [Ring B] [Algebra k B]
  [AddCommGroup V] [Module B V]
  [AddCommGroup S] [Module B S] [IsSimpleModule B S]
  [AddCommGroup T] [Module B T] [IsSimpleModule B T]

theorem off_block {J : Type*} [Fintype J]
    (ne : ¬ Nonempty (S ≃ₗ[B] T)) (L : (J → S) →ₗ[B] T) (x : J → S) :
    L x = 0 := by
  classical
  rw [← Finset.univ_sum_single x, map_sum]
  apply Finset.sum_eq_zero
  intro j _
  let f := L.comp (LinearMap.single B (fun _ => S) j)
  have hf : f = 0 := f.bijective_or_eq_zero.resolve_left fun h =>
    ne ⟨LinearEquiv.ofBijective f h⟩
  exact LinearMap.congr_fun hf (x j)

/-- Repeating the same simple projection blindly does not give an
onto map, even if each component by itself is onto. -/
theorem repeated_not_onto (f : V →ₗ[B] T) :
    ¬ Function.Surjective (fun x => (f x, f x)) := by
  letI := IsSimpleModule.nontrivial B T
  obtain ⟨t,ht⟩ := exists_ne (0 : T)
  intro hf
  obtain ⟨x,hx⟩ := hf (t,0)
  exact ht ((congrArg Prod.fst hx).symm.trans (congrArg Prod.snd hx))

variable {ι : Type u} {F : ι → Type u} [∀ i, AddCommGroup (F i)] [∀ i, Module B (F i)]
  {J : ι → Type} [Fintype ι] [∀ i, Fintype (J i)]
  [∀ i, Module k (F i)] [∀ i, IsScalarTower k B (F i)] [∀ i, FiniteDimensional k (F i)]
  [∀ i, IsSimpleModule B (F i)]

abbrev joint (a : ∀ i, J i → V →ₗ[B] F i) :
    V →ₗ[B] (∀ i, J i → F i) :=
  LinearMap.pi (fun i => LinearMap.pi (a i))

/-- Schur + splitting of the finite semisimple target. Coordinatewise
surjectivity by itself would not suffice. -/
theorem joint_onto (eig : EigenInput k)
    (distinct : ∀ i j, i ≠ j → ¬ Nonempty (F i ≃ₗ[B] F j))
    (a : ∀ i, J i → V →ₗ[B] F i)
    (ind : ∀ i, LinearIndependent k (a i)) :
    Function.Surjective (joint a) := by
  classical
  let U := LinearMap.range (joint a)
  obtain ⟨W,hW⟩ := exists_isCompl U
  let P := Submodule.IsCompl.projection hW.symm
  have killed (v : V) : P (joint a v) = 0 :=
    (Submodule.IsCompl.projection_apply_eq_zero_iff hW.symm).mpr (LinearMap.mem_range_self _ _)
  intro x
  have hz : P x = 0 := by
    funext j r
    obtain ⟨v,hv⟩ := evaluation_family eig (a j) (ind j) (x j)
    let y := x - joint a v
    have yj : y j = 0 := sub_eq_zero.mpr hv.symm
    let L : (∀ i, J i → F i) →ₗ[B] F j :=
      (LinearMap.proj r).comp ((LinearMap.proj j).comp P)
    have hy : L y = 0 := by
      rw [← Finset.univ_sum_single y, map_sum]
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : i = j
      · subst i
        rw [yj, Pi.single_zero, map_zero]
      · exact off_block (distinct i j hi)
          (L.comp (LinearMap.single B (fun i => J i → F i) i)) (y i)
    have hk : L (joint a v) = 0 := by
      change P (joint a v) j r = 0
      rw [killed]
      rfl
    change L x = 0
    unfold y at hy
    rwa [map_sub, hk, sub_zero] at hy
  exact (Submodule.IsCompl.projection_apply_eq_zero_iff hW.symm).mp hz

#print axioms off_block
#print axioms repeated_not_onto
#print axioms joint_onto
end HigherReconstruction.HHPrimitive

