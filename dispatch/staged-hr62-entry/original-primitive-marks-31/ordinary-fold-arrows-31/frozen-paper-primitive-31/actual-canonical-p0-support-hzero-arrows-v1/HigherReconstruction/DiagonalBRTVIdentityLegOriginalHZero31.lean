import HigherReconstruction.DiagonalBRTVOriginalRouteHZeroEquiv31

/-! The identity leg in the actual frozen route has the identity
ordinary action on every degree-zero class. This removes that leg
without choosing new representatives or new endpoint matches. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Route
open CategoryTheory DiagonalClasses
universe u v w
variable {k : Type u} [Field k] (C : Category.{u,v,w} k)

theorem identityLeg_originalHZero_map31
    {X Y : Table.OriginalHZeroObj31 C.dg} (f : X ⟶ Y) :
    ((identityLeg C).originalHZeroEquiv31.functor).map f = f := by
  let L := C.dg.hom X.val Y.val
  let q := pick L 0 f
  change cls L 0 (onCycles ((Table.identity C.dg).f X.val Y.val) 0 q) = f
  have h : onCycles ((Table.identity C.dg).f X.val Y.val) 0 q = q :=
    Subtype.ext rfl
  rw [h, cls_pick]

def identityLeg_originalHZeroIso31 :
    (identityLeg C).originalHZeroEquiv31.functor ≅ 𝟭 (Table.OriginalHZeroObj31 C.dg) :=
  NatIso.ofComponents (fun X => Iso.refl X) (by
    intro X Y f
    simpa only [Iso.refl_hom,Functor.id_map,Category.comp_id,Category.id_comp]
      using identityLeg_originalHZero_map31 C f)

#print axioms identityLeg_originalHZero_map31
#print axioms identityLeg_originalHZeroIso31
end HigherReconstruction.PointRecovery.Morita.Route
end
