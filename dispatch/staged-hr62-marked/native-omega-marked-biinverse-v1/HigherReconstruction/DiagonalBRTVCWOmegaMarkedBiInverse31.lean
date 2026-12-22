import HigherReconstruction.DiagonalBRTVCWBoundedSingularPost31
import HigherReconstruction.DiagonalBRTVCWBoundedSingularPreEventual31
import HigherReconstruction.DiagonalBRTVCWOmegaKernelEventualHZero31

/-! A two-sided H⁰ inverse for the original Θ/ι stalk comparison in
the actual singular Yoneda colimit. Left and right operations are the
actual pre/post actions of the same degree-zero arrow. This does not
identify an arbitrary marked Hochschild model with the colimit. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.SourceKernelStage31

open DiagonalTower (Chain)
open DiagonalClasses (H cls onH onH_cls)
open BoundedSingularHom (cochain firstIota firstIota_thetaClass)
open BoundedSingularPre (preFullChain pre_singular_theta preFull_onH_eventual_bij31)
open BoundedSingularPostStage (postFullChain31 pre_post_onH31 post_singular_theta31)
open StalkBounded (object ordinaryKernelFiniteResolution31)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

def markedTheta31 (f : Chain A.cochain B.cochain) : H (cochain k A B) 0 :=
  onH (firstIota k A B) 0 (BoundedFirstY.thetaClass k (A:=A) (B:=B) f)

def singularUnit31 (A : BoundedCoh R) : H (cochain k A A) 0 :=
  markedTheta31 k (A:=A) (B:=A) (Chain.id A.cochain)

theorem post_onH_markedTheta31 (f : Chain A.cochain B.cochain) (g : Chain B.cochain C.cochain) :
    onH (postFullChain31 k (A:=A) (B:=B) (C:=C) g) 0 (markedTheta31 k (A:=A) (B:=B) f) =
      markedTheta31 k (A:=A) (B:=C) (Chain.comp g f) := by
  simp only [markedTheta31, firstIota_thetaClass, onH_cls]
  apply congrArg (cls (cochain k A C) 0)
  exact Subtype.ext (post_singular_theta31 k f g)

theorem markedTheta31_unique_biinverse (f : Chain A.cochain B.cochain)
    (hA : Function.Bijective (onH (preFullChain k (A:=A) (B:=B) (C:=A) f) 0))
    (hB : Function.Bijective (onH (preFullChain k (A:=A) (B:=B) (C:=B) f) 0)) :
    ∃! x : H (cochain k B A) 0,
      onH (preFullChain k (A:=A) (B:=B) (C:=A) f) 0 x = singularUnit31 k A ∧
      onH (postFullChain31 k (A:=B) (B:=A) (C:=B) f) 0 x = singularUnit31 k B := by
  obtain ⟨x,hx⟩ := hA.surjective (singularUnit31 k A)
  refine ⟨x,⟨hx,?_⟩,?_⟩
  · apply hB.injective
    have hl :
        onH (postFullChain31 k (A:=A) (B:=A) (C:=B) f) 0 (singularUnit31 k A) =
          markedTheta31 k (A:=A) (B:=B) f :=
      post_onH_markedTheta31 k (Chain.id A.cochain) f
    have hr :
        onH (preFullChain k (A:=A) (B:=B) (C:=B) f) 0 (singularUnit31 k B) =
          markedTheta31 k (A:=A) (B:=B) f :=
      pre_singular_theta k f (Chain.id B.cochain)
    rw [pre_post_onH31, hx, hl, hr]
  · intro y hy
    exact hA.injective (hy.1.trans hx.symm)

variable {M N : Coh R}

theorem stalkTheta31_biinverse_of_resolution (f : M.M →ₗ[R] N.M)
    (hFin : Module.Finite R (LinearMap.ker f)) (hf : Function.Surjective f)
    (hRes : ordinaryKernelFiniteResolution31 f hFin)
    (hM : CW73KernelPreInput31 k f hFin M) (hN : CW73KernelPreInput31 k f hFin N) :
    ∃! x : H (cochain k (object N) (object M)) 0,
      onH (preFullChain k (A:=object M) (B:=object N) (C:=object M) (StalkComplex.morphism f)) 0 x =
        singularUnit31 k (object M) ∧
      onH (postFullChain31 k (A:=object N) (B:=object M) (C:=object N) (StalkComplex.morphism f)) 0 x =
        singularUnit31 k (object N) := by
  apply markedTheta31_unique_biinverse k (A:=object M) (B:=object N) (StalkComplex.morphism f)
  · exact preFull_onH_eventual_bij31 k (A:=object M) (B:=object N) (C:=object M) (StalkComplex.morphism f)
      (-1) (stalkPreOnH_hZero_eventual31 k (T:=M) f hFin hf hRes hM)
  · exact preFull_onH_eventual_bij31 k (A:=object M) (B:=object N) (C:=object N) (StalkComplex.morphism f)
      (-1) (stalkPreOnH_hZero_eventual31 k (T:=N) f hFin hf hRes hN)

#print axioms post_onH_markedTheta31
#print axioms markedTheta31_unique_biinverse
#print axioms stalkTheta31_biinverse_of_resolution
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.SourceKernelStage31
end
