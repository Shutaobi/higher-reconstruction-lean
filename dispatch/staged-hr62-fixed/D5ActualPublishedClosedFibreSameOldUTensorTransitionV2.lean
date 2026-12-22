import D5ActualPublishedClosedFibreSameOldUFaceRestrictionLaws
import D5ActualPublishedClosedFibreSameOldUFaceRestrict

/-! The actual tensor transitions of the selected old U on the
original nonreduced face supports satisfy identity and composition.
This checks the transition cocycle on successive original overlaps,
not effectivity of global sheaf descent. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalPublishedNamedFibre
universe u

variable (K : Type u) [Field K] [CharZero K]
variable {I J L : Finset (Option (Fin 5))}
variable (c i : K) (hi : i ^ 2 = -1)
variable (U : (independentOldRawScheme K).Modules)

local notation "Aχ" => NativeD5OriginalKappaOldWindowRing K
local notation "Bχ" => NativeD5OriginalKappaFibreWindowRing K c i hi
local notation "Mχ" => NativeD5OriginalKappaOldWindowUSections K U

theorem nativeD5OriginalKappaOldUWindowTensorRestrict_self :
    letI : Algebra (Aχ I) (Bχ I) := nativeD5OriginalKappaWindowAlgebra K c i hi I
    ∀ z : Bχ I ⊗[Aχ I] Mχ I,
      nativeD5OriginalKappaOldUWindowTensorRestrict K (show I ⊆ I from by intro a ha; exact ha) c i hi U z = z := by
  letI : Algebra (Aχ I) (Bχ I) := nativeD5OriginalKappaWindowAlgebra K c i hi I
  let e := nativeD5OriginalKappaOldUWindowTensorRestrict K (show I ⊆ I from by intro a ha; exact ha) c i hi U
  intro z
  change e z = z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b x =>
    calc
      e (b ⊗ₜ[Aχ I] x) =
          nativeD5OriginalKappaFibreWindowRingRestrict K (show I ⊆ I from by intro a ha; exact ha) c i hi b ⊗ₜ[Aχ I]
            nativeD5OriginalKappaOldWindowModuleRestrict K (show I ⊆ I from by intro a ha; exact ha) U x :=
        nativeD5OriginalKappaOldUWindowTensorRestrict_tmul K (show I ⊆ I from by intro a ha; exact ha) c i hi U b x
      _ = _ := by
        rw [nativeD5OriginalKappaFibreWindowRingRestrict_self K c i hi b,
          nativeD5OriginalKappaOldWindowModuleRestrict_self K U x]

theorem nativeD5OriginalKappaOldUWindowTensorRestrict_comp (h : I ⊆ J) (k : J ⊆ L) :
    letI : Algebra (Aχ I) (Bχ I) := nativeD5OriginalKappaWindowAlgebra K c i hi I
    letI : Algebra (Aχ J) (Bχ J) := nativeD5OriginalKappaWindowAlgebra K c i hi J
    letI : Algebra (Aχ L) (Bχ L) := nativeD5OriginalKappaWindowAlgebra K c i hi L
    ∀ z : Bχ I ⊗[Aχ I] Mχ I,
      nativeD5OriginalKappaOldUWindowTensorRestrict K k c i hi U
          (nativeD5OriginalKappaOldUWindowTensorRestrict K h c i hi U z) =
        nativeD5OriginalKappaOldUWindowTensorRestrict K (h.trans k) c i hi U z := by
  letI : Algebra (Aχ I) (Bχ I) := nativeD5OriginalKappaWindowAlgebra K c i hi I
  letI : Algebra (Aχ J) (Bχ J) := nativeD5OriginalKappaWindowAlgebra K c i hi J
  letI : Algebra (Aχ L) (Bχ L) := nativeD5OriginalKappaWindowAlgebra K c i hi L
  let f := nativeD5OriginalKappaOldUWindowTensorRestrict K h c i hi U
  let g := nativeD5OriginalKappaOldUWindowTensorRestrict K k c i hi U
  let e := nativeD5OriginalKappaOldUWindowTensorRestrict K (h.trans k) c i hi U
  let βh := nativeD5OriginalKappaFibreWindowRingRestrict K h c i hi
  let βk := nativeD5OriginalKappaFibreWindowRingRestrict K k c i hi
  let βe := nativeD5OriginalKappaFibreWindowRingRestrict K (h.trans k) c i hi
  let rh := nativeD5OriginalKappaOldWindowModuleRestrict K h U
  let rk := nativeD5OriginalKappaOldWindowModuleRestrict K k U
  let re := nativeD5OriginalKappaOldWindowModuleRestrict K (h.trans k) U
  intro z
  change g (f z) = e z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b x =>
    calc
      g (f (b ⊗ₜ[Aχ I] x)) = g (βh b ⊗ₜ[Aχ J] rh x) :=
        congrArg g (nativeD5OriginalKappaOldUWindowTensorRestrict_tmul K h c i hi U b x)
      _ = βk (βh b) ⊗ₜ[Aχ L] rk (rh x) :=
        nativeD5OriginalKappaOldUWindowTensorRestrict_tmul K k c i hi U (βh b) (rh x)
      _ = βe b ⊗ₜ[Aχ L] re x := by
        change
          nativeD5OriginalKappaFibreWindowRingRestrict K k c i hi (βh b) ⊗ₜ[Aχ L]
              nativeD5OriginalKappaOldWindowModuleRestrict K k U (rh x) = _
        unfold βh rh
        rw [nativeD5OriginalKappaFibreWindowRingRestrict_comp K c i hi h k b,
          nativeD5OriginalKappaOldWindowModuleRestrict_comp K U h k x]
      _ = e (b ⊗ₜ[Aχ I] x) :=
        (nativeD5OriginalKappaOldUWindowTensorRestrict_tmul K (h.trans k) c i hi U b x).symm

#print axioms nativeD5OriginalKappaOldUWindowTensorRestrict_self
#print axioms nativeD5OriginalKappaOldUWindowTensorRestrict_comp
end HigherReconstruction.D5ActualAffine
end
