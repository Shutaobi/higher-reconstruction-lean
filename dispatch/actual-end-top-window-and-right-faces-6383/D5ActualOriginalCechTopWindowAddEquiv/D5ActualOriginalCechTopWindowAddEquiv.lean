import D5ActualOriginalCechWindowAnchor

/-! Removing the outer top intersection of an original ordered face.
Both section maps are the actual restrictions on the original X,
with no choice of alternate affine chart. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]

def nativeD5OriginalCechTopWindowIncl (s : Finset (Fin 6)) :
    nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s ⟶
      nativeD5OriginalCechWindow K ⊤ s :=
  homOfLE (show nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s ≤
    (⊤ : (literalSixChartScheme K).Opens) ⊓ nativeAtlasFiniteIntersection
      (nativeD5OriginalSixOrderedAtlas K) s from le_inf le_top le_rfl)

def nativeD5OriginalCechTopWindowAddEquiv (E : (literalSixChartScheme K).Modules) (s : Finset (Fin 6)) :
    chartSections (nativeD5OriginalCechWindow K ⊤ s) E ≃+
      chartSections (nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s) E := by
  let W := nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s
  let V := nativeD5OriginalCechWindow K ⊤ s
  let F := E.val.presheaf
  let a : op V ⟶ op W := (nativeD5OriginalCechTopWindowIncl K s).op
  let b : op W ⟶ op V := (homOfLE (show V ≤ W from inf_le_right)).op
  have left : a ≫ b = 𝟙 (op V) := Subsingleton.elim _ _
  have right : b ≫ a = 𝟙 (op W) := Subsingleton.elim _ _
  exact
    { toFun := (F.map a).hom
      invFun := (F.map b).hom
      left_inv x := congrArg (fun k : F.obj (op V) ⟶ F.obj (op V) => k x)
        ((F.map_comp a b).symm.trans ((congrArg (fun k : op V ⟶ op V => F.map k) left).trans
          (F.map_id (op V))))
      right_inv x := congrArg (fun k : F.obj (op W) ⟶ F.obj (op W) => k x)
        ((F.map_comp b a).symm.trans ((congrArg (fun k : op W ⟶ op W => F.map k) right).trans
          (F.map_id (op W))))
      map_add' x y := (F.map a).hom.map_add x y }

theorem nativeD5OriginalCechTopWindowAddEquiv_apply (E : (literalSixChartScheme K).Modules)
    (s : Finset (Fin 6)) (x : chartSections (nativeD5OriginalCechWindow K ⊤ s) E) :
    nativeD5OriginalCechTopWindowAddEquiv K E s x =
      E.val.presheaf.map (nativeD5OriginalCechTopWindowIncl K s).op x := rfl

#print axioms nativeD5OriginalCechTopWindowIncl
#print axioms nativeD5OriginalCechTopWindowAddEquiv
#print axioms nativeD5OriginalCechTopWindowAddEquiv_apply
end HigherReconstruction.D5ActualAffine
end
