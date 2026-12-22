import D5ActualAtlasLocalEndMeetLift
import D5ActualStructureModuleFiniteProjective

/-! Rank-one endomorphisms of the genuine meet coefficient of T, for
one actual global functional to the original structure sheaf. These
are the individual evaluation summands for the selected VdB bundle. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite

universe u
variable {X : Scheme.{u}} {T : X.Modules}

def nativeActualFunctionalAt (V : X.Opens) (p : T ⟶ nativeStructureModule X) :
    chartSections V T →ₗ[chartRing V] chartRing V :=
  (p.val.app (op V)).hom

def nativeActualFunctionalRankOneAt (V : X.Opens) (p : T ⟶ nativeStructureModule X)
    (m : chartSections V T) : Module.End (chartRing V) (chartSections V T) where
  toFun x := nativeActualFunctionalAt V p x • m
  map_add' x y := by
    let q := nativeActualFunctionalAt V p
    change q (x + y) • m = q x • m + q y • m
    rw [q.map_add, add_smul]
  map_smul' a x := by
    let q := nativeActualFunctionalAt V p
    change q (a • x) • m = a • (q x • m)
    calc
      _ = (a * q x) • m := congrArg (fun r : chartRing V => r • m) (map_smul q a x)
      _ = _ := mul_smul a (q x) m

def nativeActualFunctionalRankOneFamily (W : X.Opens) (p : T ⟶ nativeStructureModule X)
    (m : chartSections W T) : AtlasLocalEnd T W where
  on V h := nativeActualFunctionalRankOneAt V p (nativeActualSectionsRestriction W V h T m)
  natural U V h hU x := by
    let f : op U ⟶ op V := (homOfLE h).op
    let a := (X.ringCatSheaf.val.map f).hom
    let u : chartSections U T := nativeActualSectionsRestriction W U hU T m
    let v : chartSections V T := nativeActualSectionsRestriction W V (h.trans hU) T m
    let s : chartRing U := nativeActualFunctionalAt U p x
    have hs : nativeActualFunctionalAt V p (T.val.map f x) = a s :=
      PresheafOfModules.naturality_apply p.val f x
    have hm : v = T.val.map f u := nativeActualSectionsRestriction_comp_apply W U V hU h T m
    change nativeActualFunctionalAt V p (T.val.map f x) • v = T.val.map f (s • u)
    exact (congrArg₂ (fun (r : chartRing V) (y : chartSections V T) => r • y) hs hm).trans
      (T.val.map_smul f s u).symm

def nativeActualMeetFunctionalRankOne (W : X.Opens) (p : T ⟶ nativeStructureModule X)
    (m : chartSections W T) : End (nativeActualMeetCoefficientSheaf W T) :=
  (nativeActualFunctionalRankOneFamily W p m).meetEnd

theorem nativeActualMeetFunctionalRankOne_insideRead
    (W V : X.Opens) (h : V ≤ W) (p : T ⟶ nativeStructureModule X) (m : chartSections W T) :
    nativeActualMeetInsideEndRead W V h T (nativeActualMeetFunctionalRankOne W p m) =
      nativeActualFunctionalRankOneAt V p (nativeActualSectionsRestriction W V h T m) :=
  (nativeActualFunctionalRankOneFamily W p m).meetEnd_inside_read V h

#print axioms nativeActualFunctionalAt
#print axioms nativeActualFunctionalRankOneAt
#print axioms nativeActualFunctionalRankOneFamily
#print axioms nativeActualMeetFunctionalRankOne_insideRead
end HigherReconstruction.D5ActualAffine
end
