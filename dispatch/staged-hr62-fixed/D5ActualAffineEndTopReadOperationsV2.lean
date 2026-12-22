import D5ActualAffineEndTopReadUnique
import D5ActualSectionsEndFaceComposition

/-! Operations on actual natural End families on an affine open.
Each scalar on each smaller open is the actual restricted base scalar. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {T : X.Modules} {W : X.Opens}

def AtlasLocalEnd.addLocal (P Q : AtlasLocalEnd T W) : AtlasLocalEnd T W where
  on V h := P.on V h + Q.on V h
  natural U V h hU x := by
    simp only [LinearMap.add_apply, map_add]
    exact congrArg₂ (· + ·) (P.natural U V h hU x) (Q.natural U V h hU x)

def AtlasLocalEnd.baseSMulLocal {B : Type u} [CommRing B]
    (a : B →+* chartRing (⊤ : X.Opens))
    (b : B) (P : AtlasLocalEnd T W) : AtlasLocalEnd T W where
  on V h := by
    let D : CommRingCat.{u} := X.presheaf.obj (op V)
    let c : D := nativeActualOpenBaseScalar a V b
    let f : Module.End D (chartSections V T) := P.on V h
    exact c • f
  natural U V h hU x := by
    let y := P.on U hU x
    let ρ := (homOfLE h).op
    have eq := nativeActualOpenBaseScalar_face a U V h b
    have act := T.val.map_smul ρ (nativeActualOpenBaseScalar a U b) y
    have n := P.natural U V h hU x
    calc
      _ = nativeActualOpenBaseScalar a V b • P.on V (h.trans hU) (T.val.map ρ x) := rfl
      _ = nativeActualOpenBaseScalar a V b • T.val.map ρ y :=
        congrArg (fun z : chartSections V T => nativeActualOpenBaseScalar a V b • z) n
      _ = _ := (congrArg (fun z : chartRing V => z • T.val.map ρ y) eq).symm.trans act.symm

#print axioms AtlasLocalEnd.addLocal
#print axioms AtlasLocalEnd.baseSMulLocal
end HigherReconstruction.D5ActualAffine
end
