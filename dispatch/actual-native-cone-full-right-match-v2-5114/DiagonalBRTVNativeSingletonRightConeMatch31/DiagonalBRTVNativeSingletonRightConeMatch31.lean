import HigherReconstruction.DiagonalBRTVNativeSingletonRightConeBothHomotopies31

/-! The same represented native cone is isomorphic to the literal
right-module cone in ordinary H⁰, with the original graded-natural
comparison itself as the forward closed arrow. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalRight DiagonalNativeSizedRight31 NativeSizedDGRight31
open DiagonalClasses (cls cls_eq)
universe u
variable {k : Type u} [Field k] {S : Type (u+1)}
variable {L : Table.{u,u+1,u+1} k S} {X Y Z : S}

theorem Test.singletonRightCone_match31 (c : L.Test X Y Z) (hc : c.represents) :
    ∃ m : (sizedRightAllTable31 (singletonRightSource31 L)).Match
        (singletonRightCone31 c.f) (singletonRightRep31 L Z),
      m.f.val = c.singletonRightClosedCompare31 := by
  let C := singletonRightCone31 c.f
  let R := singletonRightRep31 L Z
  let T := sizedRightAllTable31 (singletonRightSource31 L)
  let e : (maps C R).X 0 := c.singletonRightClosedCompare31
  have he : (maps C R).d 0 e = 0 := closed_d c.singletonRightConeComparison31
  obtain ⟨g,hg,⟨H,hH⟩,⟨K,hK⟩⟩ := c.singletonRightCone_bothHomotopies31 hc
  have gf : T.comp (zero_add (0:ℤ)) (degreeZero (L:=T) (U:=R) (V:=C) ⟨g,hg⟩)
      (degreeZero (L:=T) (U:=C) (V:=R) ⟨e,he⟩) = T.ident C := by
    rw [degreeZero,degreeZero,comp_cls,ident]
    apply (cls_eq _ _).mpr
    exact (DiagonalEnriched.boundary_at _).mpr ⟨K,hK⟩
  have fg : T.comp (zero_add (0:ℤ)) (degreeZero (L:=T) (U:=C) (V:=R) ⟨e,he⟩)
      (degreeZero (L:=T) (U:=R) (V:=C) ⟨g,hg⟩) = T.ident R := by
    rw [degreeZero,degreeZero,comp_cls,ident]
    apply (cls_eq _ _).mpr
    exact (DiagonalEnriched.boundary_at _).mpr ⟨H,hH⟩
  exact ⟨⟨⟨e,he⟩,⟨g,hg⟩,gf,fg⟩,rfl⟩

#print axioms Test.singletonRightCone_match31
end HigherReconstruction.PointRecovery.Morita.Table
end
