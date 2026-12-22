import D5ActualAffineEndTopReadOperations

/-! Linear restriction of the actual top sections' endomorphism
on an affine open, through the same sheaf T and its real principal basis. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open NativeActualCechLocalizedFaces
universe u
variable {X : Scheme.{u}} {T : X.Modules} {W V : X.Opens}
variable {B : Type u} [CommRing B]

def NativeOriginalAtlasOverlapData.chartEndRestrictLinear
    (D : NativeOriginalAtlasOverlapData T W W)
    (a : B →+* chartRing (⊤ : X.Opens)) (hV : V ≤ W) :
    letI : Module B (NativeActualEndOnOpen T W) := nativeActualEndOnOpenBaseModule a W T
    letI : Module B (NativeActualEndOnOpen T V) := nativeActualEndOnOpenBaseModule a V T
    NativeActualEndOnOpen T W →ₗ[B] NativeActualEndOnOpen T V := by
  letI : Module B (NativeActualEndOnOpen T W) := nativeActualEndOnOpenBaseModule a W T
  letI : Module B (NativeActualEndOnOpen T V) := nativeActualEndOnOpenBaseModule a V T
  refine
    { toFun := fun f => (D.chartEndFromTop f).val.on V hV
      map_add' := ?_
      map_smul' := ?_ }
  · intro f g
    let P := (D.chartEndFromTop f).val
    let Q := (D.chartEndFromTop g).val
    let L := D.chartEndFromTop (f + g)
    have top : L.val.on W le_rfl = (P.addLocal Q).on W le_rfl :=
      L.property.trans
        (congrArg₂ (· + ·) (D.chartEndFromTop f).property (D.chartEndFromTop g).property).symm
    exact D.localEnd_agreeAt_of_top L.val (P.addLocal Q) top V hV
  · intro b f
    let P := (D.chartEndFromTop f).val
    let L := D.chartEndFromTop (b • f)
    have top : L.val.on W le_rfl = (P.baseSMulLocal a b).on W le_rfl :=
      L.property.trans
        (congrArg (fun z : NativeActualEndOnOpen T W => b • z) (D.chartEndFromTop f).property).symm
    exact D.localEnd_agreeAt_of_top L.val (P.baseSMulLocal a b) top V hV

theorem NativeOriginalAtlasOverlapData.chartEndRestrictLinear_reads
    (D : NativeOriginalAtlasOverlapData T W W)
    (a : B →+* chartRing (⊤ : X.Opens)) (hV : V ≤ W)
    (f : NativeActualEndOnOpen T W) (x : chartSections W T) :
    D.chartEndRestrictLinear a hV f (nativeActualSectionsRestriction W V hV T x) =
      nativeActualSectionsRestriction W V hV T (f x) := by
  let L := D.chartEndFromTop f
  have h := L.val.natural W V hV le_rfl x
  rw [L.property] at h
  exact h

theorem NativeOriginalAtlasOverlapData.chartEndRestrictLinear_same_global
    (D : NativeOriginalAtlasOverlapData T W W)
    (a : B →+* chartRing (⊤ : X.Opens)) (hV : V ≤ W) (g : End T) :
    D.chartEndRestrictLinear a hV (evalLinear W T g) = evalLinear V T g := by
  exact D.localEnd_agreeAt_of_top
    (D.chartEndFromTop (evalLinear W T g)).val (globalEnd_onOriginalChart W g)
    (D.chartEndFromTop (evalLinear W T g)).property V hV

#print axioms NativeOriginalAtlasOverlapData.chartEndRestrictLinear
#print axioms NativeOriginalAtlasOverlapData.chartEndRestrictLinear_reads
#print axioms NativeOriginalAtlasOverlapData.chartEndRestrictLinear_same_global
end HigherReconstruction.D5ActualAffine
end
