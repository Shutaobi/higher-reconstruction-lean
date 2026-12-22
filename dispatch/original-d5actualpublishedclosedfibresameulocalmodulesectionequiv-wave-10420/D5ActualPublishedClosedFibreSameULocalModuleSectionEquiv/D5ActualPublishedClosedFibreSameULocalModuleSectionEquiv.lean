import D5ActualPublishedClosedFibreSameULocalModule
import D5ActualPublishedClosedFibreWindowMatrixRingCoordinate

/-! The kernel sheaf of the actual matrix idempotent on a literal
fibre window has sections on that window exactly the original
rho-tensored same-U module. Its two comparison maps are induced
by the given inclusion and projection of that finite free split. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5ActualAffine
open GenericDoubleRoot Weyl Singular HROriginalKMIndependentOldRawAtlas
open scoped TensorProduct
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (U : (independentOldRawScheme K).Modules) (c i : K) (hi : i ^ 2 = -1)
variable (pt : NativeActualTPointwiseSplit U (⊤ : (independentOldRawScheme K).Opens))
variable (s : Finset (Fin 6)) (hs : s.Nonempty)

def nativeD5OriginalKappaSameULocalModuleSectionEquiv :
    let I := s.image nativeD5SixChartIndex
    let A := NativeD5OriginalKappaOldWindowRing K I
    let B := NativeD5OriginalKappaFibreWindowRing K c i hi I
    let M := NativeD5OriginalKappaOldWindowUSections K U I
    let W := publishedClosedFibreFiniteOpen K c i hi I
    letI : Algebra A B := nativeD5OriginalKappaWindowAlgebra K c i hi I
    chartSections W (nativeD5OriginalKappaSameULocalModule K U c i hi pt s hs) ≃ₗ[B] (B ⊗[A] M) := by
  let I := s.image nativeD5SixChartIndex
  let A := NativeD5OriginalKappaOldWindowRing K I
  let B := NativeD5OriginalKappaFibreWindowRing K c i hi I
  let M := NativeD5OriginalKappaOldWindowUSections K U I
  let W := publishedClosedFibreFiniteOpen K c i hi I
  letI : Algebra A B := nativeD5OriginalKappaWindowAlgebra K c i hi I
  let N := B ⊗[A] M
  let F := nativeD5OriginalKappaSameUFiniteFace_chosenFreeSectionSplit K U c i hi pt s hs
  let P := nativeD5OriginalKappaWindowFreeSheaf K c i hi I F.n
  let T := nativeD5OriginalKappaSameULocalModule K U c i hi pt s hs
  let e : P ⟶ P := nativeD5OriginalKappaSameULocalProjector K U c i hi pt s hs
  have he : e ≫ e = e := nativeD5OriginalKappaSameULocalProjector_idempotent K U c i hi pt s hs
  let inc : T ⟶ P := nativeActualModuleFixedInclusion e
  let pr : P ⟶ T := nativeActualModuleFixedProjection e he
  let a : chartSections W T →ₗ[B] chartSections W P := (inc.val.app (op W)).hom
  let b : chartSections W P →ₗ[B] chartSections W T := (pr.val.app (op W)).hom
  let g : Module.End B (chartSections W P) := (e.val.app (op W)).hom
  let v : chartSections W P ≃ₗ[B] (Fin F.n → B) :=
    nativeD5OriginalKappaWindowFreeRingCoordinates K c i hi I F.n
  let fwd : chartSections W T →ₗ[B] N := F.projection.comp (v.toLinearMap.comp a)
  let back : N →ₗ[B] chartSections W T := b.comp (v.symm.toLinearMap.comp F.inclusion)
  have hact (x : chartSections W P) : v (g x) = F.projector (v x) := by
    funext j
    exact (nativeD5OriginalKappaWindowMatrixEnd_ringCoordinate K c i hi I F.n
      F.scalarMatrix x j).trans (F.scalarMatrix_apply (v x) j)
  have h₁ (x : chartSections W T) : b (a x) = x :=
    congrArg (fun q : T ⟶ T => q.val.app (op W) x) (nativeActualModuleFixedInclusion_split e he)
  have h₂ (x : chartSections W P) : a (b x) = g x :=
    congrArg (fun q : P ⟶ P => q.val.app (op W) x) (nativeActualModuleFixedProjection_projector e he)
  have h₃ (x : chartSections W T) : g (a x) = a x :=
    congrArg (fun q : T ⟶ P => q.val.app (op W) x) (nativeActualModuleFixedInclusion_reads e)
  have hright : fwd.comp back = LinearMap.id := by
    apply LinearMap.ext
    intro x
    let y := v.symm (F.inclusion x)
    change F.projection (v (a (b y))) = x
    calc
      _ = F.projection (v (g y)) := congrArg (fun z => F.projection (v z)) (h₂ y)
      _ = F.projection (F.projector (v y)) := congrArg F.projection (hact y)
      _ = F.projection (F.projector (F.inclusion x)) :=
        congrArg (fun z => F.projection (F.projector z)) (v.apply_symm_apply (F.inclusion x))
      _ = F.projection (F.inclusion x) :=
        congrArg (fun z => F.projection (F.inclusion z)) (DFunLike.congr_fun F.split x)
      _ = x := DFunLike.congr_fun F.split x
  have hleft : back.comp fwd = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change b (v.symm (F.projector (v (a x)))) = x
    calc
      _ = b (v.symm (v (g (a x)))) := congrArg (fun z => b (v.symm z)) (hact (a x)).symm
      _ = b (g (a x)) := congrArg b (v.symm_apply_apply (g (a x)))
      _ = b (a x) := congrArg b (h₃ x)
      _ = x := h₁ x
  exact LinearEquiv.ofLinear fwd back hright hleft

#print axioms nativeD5OriginalKappaSameULocalModuleSectionEquiv
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
end
