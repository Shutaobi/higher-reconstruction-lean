import HigherReconstruction.DiagonalBRTVTableHomLiftDownMatch31
import HigherReconstruction.DiagonalBRTVOriginalRouteHZeroEquiv31

/-! Use the genuine H⁰ linear equivalence of the same Hom-lifted
small tables. Ids and composites use the already audited classes.
Normalizing a directed dg comparison can then be checked in lifted
coordinates without assuming an unlifted naturality statement. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open CategoryTheory Table
universe u v w a
variable {k : Type u} [Field k] {O : Type w} (T : Table.{u,v,w} k O)

def liftOriginalHZeroFunctor31 : OriginalHZeroObj31 T ⥤ OriginalHZeroObj31 (liftTable T) where
  obj X := ⟨X.val⟩
  map {X Y} f := liftHGradeEquiv31 (T.hom X.val Y.val) 0 f
  map_id X := liftHGradeEquiv_ident31 T X.val
  map_comp f g := liftHGradeEquiv_comp31 T (zero_add 0) g f

instance liftOriginalHZeroFunctor_full31 : (liftOriginalHZeroFunctor31 T).Full where
  map_surjective := by
    intro X Y f
    exact (liftHGradeEquiv31 (T.hom X.val Y.val) 0).surjective f

instance liftOriginalHZeroFunctor_faithful31 : (liftOriginalHZeroFunctor31 T).Faithful where
  map_injective := by
    intro X Y f g h
    exact (liftHGradeEquiv31 (T.hom X.val Y.val) 0).injective h

variable {X Y : OriginalHZeroObj31 T}

theorem liftOriginalHZeroFunctor_map_down31 (f : (liftOriginalHZeroFunctor31 T).obj X ⟶ (liftOriginalHZeroFunctor31 T).obj Y) :
    (liftOriginalHZeroFunctor31 T).map ((liftHGradeEquiv31 (T.hom X.val Y.val) 0).symm f) = f :=
  (liftHGradeEquiv31 (T.hom X.val Y.val) 0).apply_symm_apply f

def downLiftedOriginalHZeroObjIso31 (i : (liftOriginalHZeroFunctor31 T).obj X ≅ (liftOriginalHZeroFunctor31 T).obj Y) : X ≅ Y where
  hom := (liftHGradeEquiv31 (T.hom X.val Y.val) 0).symm i.hom
  inv := (liftHGradeEquiv31 (T.hom Y.val X.val) 0).symm i.inv
  hom_inv_id := by
    apply (liftOriginalHZeroFunctor31 T).map_injective
    rw [Functor.map_comp, (liftOriginalHZeroFunctor31 T).map_id X,
      liftOriginalHZeroFunctor_map_down31 T (X:=X) (Y:=Y) i.hom,
      liftOriginalHZeroFunctor_map_down31 T (X:=Y) (Y:=X) i.inv]
    exact i.hom_inv_id
  inv_hom_id := by
    apply (liftOriginalHZeroFunctor31 T).map_injective
    rw [Functor.map_comp, (liftOriginalHZeroFunctor31 T).map_id Y,
      liftOriginalHZeroFunctor_map_down31 T (X:=Y) (Y:=X) i.inv,
      liftOriginalHZeroFunctor_map_down31 T (X:=X) (Y:=Y) i.hom]
    exact i.inv_hom_id

theorem map_downLiftedOriginalHZeroObjIso_hom31 (i : (liftOriginalHZeroFunctor31 T).obj X ≅ (liftOriginalHZeroFunctor31 T).obj Y) :
    (liftOriginalHZeroFunctor31 T).map (downLiftedOriginalHZeroObjIso31 T i).hom = i.hom :=
  liftOriginalHZeroFunctor_map_down31 T i.hom

def downLiftedOriginalHZeroNatIso31 {Z : Type a} [CategoryTheory.Category Z]
    (P Q : Z ⥤ OriginalHZeroObj31 T) (i : P ⋙ (liftOriginalHZeroFunctor31 T) ≅ Q ⋙ (liftOriginalHZeroFunctor31 T)) : P ≅ Q :=
  NatIso.ofComponents (fun x => downLiftedOriginalHZeroObjIso31 T (i.app x)) (by
    intro x y f
    apply (liftOriginalHZeroFunctor31 T).map_injective
    rw [Functor.map_comp, Functor.map_comp, map_downLiftedOriginalHZeroObjIso_hom31,
      map_downLiftedOriginalHZeroObjIso_hom31]
    exact i.hom.naturality f)

#print axioms liftOriginalHZeroFunctor31
#print axioms liftOriginalHZeroFunctor_full31
#print axioms liftOriginalHZeroFunctor_faithful31
#print axioms downLiftedOriginalHZeroObjIso31
#print axioms downLiftedOriginalHZeroNatIso31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
