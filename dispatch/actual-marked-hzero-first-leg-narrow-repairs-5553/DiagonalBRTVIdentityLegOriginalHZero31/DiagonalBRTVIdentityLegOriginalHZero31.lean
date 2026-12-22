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
  obtain ⟨x,rfl⟩ := (exacts L 0).mkQ_surjective f
  let m := (Table.identity C.dg).f X.val Y.val
  change onH m 0 (cls L 0 x) = cls L 0 x
  calc
    _ = cls L 0 (onCycles m 0 x) := by rw [onH_cls]
    _ = _ := congrArg (cls L 0) (Subtype.ext rfl)

def identityLeg_originalHZeroIso31 :
    (identityLeg C).originalHZeroEquiv31.functor ≅ 𝟭 (Table.OriginalHZeroObj31 C.dg) :=
  NatIso.ofComponents (fun X => Iso.refl X) (by
    intro X Y f
    let g : X ⟶ Y := ((identityLeg C).originalHZeroEquiv31.functor).map f
    change g ≫ 𝟙 Y = 𝟙 X ≫ f
    calc
      g ≫ 𝟙 Y = g := CategoryTheory.Category.comp_id g
      _ = f := identityLeg_originalHZero_map31 C f
      _ = _ := (CategoryTheory.Category.id_comp f).symm)

#print axioms identityLeg_originalHZero_map31
#print axioms identityLeg_originalHZeroIso31
end HigherReconstruction.PointRecovery.Morita.Route
end
