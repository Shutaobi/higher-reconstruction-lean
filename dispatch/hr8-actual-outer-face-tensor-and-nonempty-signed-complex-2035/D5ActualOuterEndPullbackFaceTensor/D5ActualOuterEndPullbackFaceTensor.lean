import D5ActualPullbackEndFaceSquare
import D5ActualChartOuterBaseEndScaled

/-! The A-linear local Čech face uses the true localized End restrictions
on both sides. For one pure tensor, scalar compatibility is the actual
structure-sheaf face law; the unscaled map is forced by the same
original module pullback square. No End-face equality is posited. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct
universe u
variable {X Y : Scheme.{u}} {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
variable {aX : B →+* chartRing (⊤ : X.Opens)} {aY : A →+* chartRing (⊤ : Y.Opens)}

theorem nativeActualOuterEndPullback_face_tmul
    (g : Y ⟶ X) (T : X.Modules) (T' : Y.Modules) (U V : X.Opens) (h : V ≤ U)
    (h' : g ⁻¹ᵁ V ≤ g ⁻¹ᵁ U)
    (S : Submonoid (X.presheaf.obj (op U)))
    (S' : Submonoid (Y.presheaf.obj (op (g ⁻¹ᵁ U))))
    (ringLoc : NativeActualRingLocalizes U V h S) (modLoc : NativeActualModuleLocalizes U V h T S)
    (orig : NativeActualEndLocalization U V h T S)
    (new : NativeActualEndLocalization (g ⁻¹ᵁ U) (g ⁻¹ᵁ V) h' T' S')
    (PU : NativeActualChartModulePullback g U T T') (PV : NativeActualChartModulePullback g V T T')
    (CU : NativeActualOuterRingSquare g U aX aY) (CV : NativeActualOuterRingSquare g V aX aY)
    (finU : Module.Finite (X.presheaf.obj (op U)) (chartSections U T))
    (projU : Module.Projective (X.presheaf.obj (op U)) (chartSections U T))
    (finV : Module.Finite (X.presheaf.obj (op V)) (chartSections V T))
    (projV : Module.Projective (X.presheaf.obj (op V)) (chartSections V T))
    (square : ∀ x : chartSections U T,
      PV.sections (nativeActualSectionsRestriction U V h T x) =
        nativeActualSectionsRestriction (g ⁻¹ᵁ U) (g ⁻¹ᵁ V) h' T' (PU.sections x))
    (a : A) (f : NativeActualEndOnOpen T U) :
    letI : Algebra B (NativeActualEndOnOpen T U) := nativeActualEndOnOpenBaseAlgebra aX U T
    letI : Algebra B (NativeActualEndOnOpen T V) := nativeActualEndOnOpenBaseAlgebra aX V T
    new.map (PU.actualOuterEndPullbackAlg CU finU projU (a ⊗ₜ[B] f)) =
      PV.actualOuterEndPullbackAlg CV finV projV (a ⊗ₜ[B] orig.map f) := by
  let RU : CommRingCat.{u} := X.presheaf.obj (op U)
  let RV : CommRingCat.{u} := X.presheaf.obj (op V)
  let DU : CommRingCat.{u} := nativeActualPullbackRing g U
  let DV : CommRingCat.{u} := nativeActualPullbackRing g V
  letI : Algebra RU DU := (g.app U).hom.toAlgebra
  letI : Algebra RV DV := (g.app V).hom.toAlgebra
  letI : Algebra B (NativeActualEndOnOpen T U) := nativeActualEndOnOpenBaseAlgebra aX U T
  letI : Algebra B (NativeActualEndOnOpen T V) := nativeActualEndOnOpenBaseAlgebra aX V T
  let onU (f : NativeActualEndOnOpen T U) : NativeActualEndOnOpen T' (g ⁻¹ᵁ U) :=
    PU.actualEndPullbackAlg finU projU ((1 : DU) ⊗ₜ[RU] f)
  let onV (f : NativeActualEndOnOpen T V) : NativeActualEndOnOpen T' (g ⁻¹ᵁ V) :=
    PV.actualEndPullbackAlg finV projV ((1 : DV) ⊗ₜ[RV] f)
  have readU (f : NativeActualEndOnOpen T U) (x : chartSections U T) :
      onU f (PU.sections x) = PU.sections (f x) :=
    (PU.actualEndPullbackAlg_tmul_reads_original finU projU f x (1 : DU)).trans (one_smul DU _)
  have readV (f : NativeActualEndOnOpen T V) (x : chartSections V T) :
      onV f (PV.sections x) = PV.sections (f x) :=
    (PV.actualEndPullbackAlg_tmul_reads_original finV projV f x (1 : DV)).trans (one_smul DV _)
  have base := nativeActualPullbackEndFace_commutes g T T' U V h h' S S' ringLoc modLoc
    orig new PU PV onU onV readU readV square f
  let dU : DU := nativeActualOpenBaseScalar aY (g ⁻¹ᵁ U) a
  let dV : DV := nativeActualOpenBaseScalar aY (g ⁻¹ᵁ V) a
  letI : Module DU (NativeActualEndOnOpen T' (g ⁻¹ᵁ V)) :=
    nativeActualEndOnOpenModule (g ⁻¹ᵁ U) (g ⁻¹ᵁ V) h' T'
  have prescale : new.map (dU • onU f) = dV • new.map (onU f) := by
    have sc := new.map.map_smul dU (onU f)
    change new.map (dU • onU f) =
      ((Y.presheaf.map (homOfLE h').op).hom dU) • new.map (onU f) at sc
    exact sc.trans (congrArg (fun s : DV => s • new.map (onU f))
      (nativeActualOpenBaseScalar_face aY (g ⁻¹ᵁ U) (g ⁻¹ᵁ V) h' a))
  calc
    _ = new.map (dU • onU f) :=
      congrArg new.map (PU.actualOuterEndPullbackAlg_tmul_eq_scaled_local CU finU projU a f)
    _ = dV • new.map (onU f) := prescale
    _ = dV • onV (orig.map f) := congrArg (fun e : NativeActualEndOnOpen T' (g ⁻¹ᵁ V) => dV • e) base
    _ = _ := (PV.actualOuterEndPullbackAlg_tmul_eq_scaled_local CV finV projV a (orig.map f)).symm

#print axioms nativeActualOuterEndPullback_face_tmul
end HigherReconstruction.D5ActualAffine
end
