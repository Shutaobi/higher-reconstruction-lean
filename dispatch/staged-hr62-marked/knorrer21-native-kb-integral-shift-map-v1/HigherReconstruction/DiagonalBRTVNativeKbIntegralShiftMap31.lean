import HigherReconstruction.DiagonalBRTVNativeKbIntegralShift31

/-! The actual K^b shift reads on represented maps and on equality of
two integer indices. This fixes the endpoint casts used by the
coherent zero/addition maps without choosing any representatives. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
open CategoryTheory
universe u
variable {R : Type u} [CommRing R]

private theorem actualNativeKbShiftMap_heq31
    {F G : BoundedCoh R ⥤ Kbounded R} (h : F = G)
    {A B : BoundedCoh R} (f : A ⟶ B) : HEq (F.map f) (G.map f) := by
  cases h
  rfl

theorem actualNativeKbIntegralShift_map_chain31 {A B : BoundedCoh R} (r : ℤ)
    (f : A ⟶ B) :
    (actualNativeKbIntegralShift31 R r).map ((chainToKb R).map f) =
      (chainToKb R).map ((nativeShiftBoundedFunctor31 R r).map f) :=
  eq_of_heq (actualNativeKbShiftMap_heq31 (actualNativeKbIntegralShift_fac31 R r) f)

theorem actualNativeKbIntegralShift_param_chain31 (A : BoundedCoh R)
    {r s : ℤ} (h : r = s) :
    eqToHom (congrArg
      (fun t : ℤ => (actualNativeKbIntegralShift31 R t).obj ((chainToKb R).obj A)) h) =
        (chainToKb R).map (eqToHom (congrArg (nativeShift31 A) h)) := by
  cases h
  exact ((chainToKb R).map_id (nativeShift31 A r)).symm

#print axioms actualNativeKbIntegralShift_map_chain31
#print axioms actualNativeKbIntegralShift_param_chain31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
end
