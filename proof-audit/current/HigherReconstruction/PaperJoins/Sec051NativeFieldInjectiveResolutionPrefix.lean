import HigherReconstruction.PaperJoins.Sec051NativeFieldCoinducedInjectiveEmbedding

/- The actual first three terms of an injective resolution, obtained by
iterating the previously proved embeddings into coinduced injectives.
Each differential factors through the literal cokernel of the preceding
map, hence the two exactness equalities are actual linear map kernels. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt.InjectiveRead
universe u
variable {Z : Type u} [CommRing Z]

private theorem actualKernelOfQuotientEmbedding51 {N E : Type u}
    [AddCommGroup N] [Module Z N] [AddCommGroup E] [Module Z E]
    (P : Submodule Z N) (j : (N ⧸ P) →ₗ[Z] E) (hj : Function.Injective j) :
    LinearMap.ker (j.comp P.mkQ) = P := by
  ext x
  change j (P.mkQ x) = 0 ↔ x ∈ P
  rw [← j.map_zero, hj.eq_iff]
  exact Submodule.Quotient.mk_eq_zero P

variable (Z) (B : Type u) [AddCommGroup B] [Module Z B]

structure NativeFieldInjectivePrefix51 where
  E : Type u
  F : Type u
  G : Type u
  [EGroup : AddCommGroup E]
  [EModule : Module Z E]
  [EInjective : Module.Injective Z E]
  [FGroup : AddCommGroup F]
  [FModule : Module Z F]
  [FInjective : Module.Injective Z F]
  [GGroup : AddCommGroup G]
  [GModule : Module Z G]
  [GInjective : Module.Injective Z G]
  j : B →ₗ[Z] E
  f : E →ₗ[Z] F
  g : F →ₗ[Z] G
  hj : Function.Injective j
  h0 : LinearMap.ker f = LinearMap.range j
  h1 : LinearMap.ker g = LinearMap.range f

attribute [instance] NativeFieldInjectivePrefix51.EGroup NativeFieldInjectivePrefix51.EModule
  NativeFieldInjectivePrefix51.EInjective NativeFieldInjectivePrefix51.FGroup
  NativeFieldInjectivePrefix51.FModule NativeFieldInjectivePrefix51.FInjective
  NativeFieldInjectivePrefix51.GGroup NativeFieldInjectivePrefix51.GModule NativeFieldInjectivePrefix51.GInjective

variable (k : Type u) [Field k] [Algebra k Z]
def actualNativeFieldInjectivePrefix51 : NativeFieldInjectivePrefix51 Z B := by
  let i0 := fieldCoinducedEmbedding51 k Z B
  let i1 := fieldCoinducedEmbedding51 k Z (i0.E ⧸ LinearMap.range i0.hom)
  let f : i0.E →ₗ[Z] i1.E := i1.hom.comp (LinearMap.range i0.hom).mkQ
  let i2 := fieldCoinducedEmbedding51 k Z (i1.E ⧸ LinearMap.range f)
  let g : i1.E →ₗ[Z] i2.E := i2.hom.comp (LinearMap.range f).mkQ
  exact {
    E := i0.E, F := i1.E, G := i2.E,
    j := i0.hom, f := f, g := g,
    hj := i0.mono,
    h0 := actualKernelOfQuotientEmbedding51 (LinearMap.range i0.hom) i1.hom i1.mono,
    h1 := actualKernelOfQuotientEmbedding51 (LinearMap.range f) i2.hom i2.mono }

#print axioms actualNativeFieldInjectivePrefix51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt.InjectiveRead
end
