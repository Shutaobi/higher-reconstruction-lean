import HigherReconstruction.DiagonalBRTVInputs
import HigherReconstruction.DiagonalBRTVSYStalkSelectedFirstLocalization

/-! The ordinary categories on the existing coherent modules and on
the original dg table's H⁰. No arbitrary Hom is introduced: the projection
and its identity and composition proofs are exactly S.coh. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalTower
open CategoryTheory (Functor)
open SYStalk.StalkBounded
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]
set_option maxHeartbeats 900000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 200000

structure OriginalTableHZero31 (S : Category.{u,u,u+1} k) where
  obj : S.Obj

namespace OriginalTableHZero31
variable {S : Category.{u,u,u+1} k}

instance category31 : CategoryTheory.Category.{u} (OriginalTableHZero31 S) where
  Hom A B := S.dg.Hom A.obj B.obj 0
  id A := S.dg.ident A.obj
  comp f g := S.dg.comp (zero_add 0) g f
  id_comp f := (Table.unitH f).2
  comp_id f := (Table.unitH f).1
  assoc f g h := (S.dg.reassocH (zero_add 0) (zero_add 0) (zero_add 0) (zero_add 0) h g f).symm
end OriginalTableHZero31

structure OriginalCohCat31 (R : Type u) [CommRing R] where
  coh : Coh R

namespace OriginalCohCat31
open CategoryTheory
instance category31 : CategoryTheory.Category.{u} (OriginalCohCat31 R) where
  Hom A B := A.coh.M →ₗ[R] B.coh.M
  id _ := LinearMap.id
  comp f g := g.comp f
  id_comp _ := LinearMap.ext fun _ => rfl
  comp_id _ := LinearMap.ext fun _ => rfl
  assoc _ _ _ := LinearMap.ext fun _ => rfl

private theorem originalStalkChain_ext31 {A B : Coh R}
    {f g : Chain (SYStalk.StalkComplex.single A) (SYStalk.StalkComplex.single B)}
    (h : ∀ i (z : (SYStalk.StalkComplex.single A).X i), f.app i z = g.app i z) : f = g := by
  have ha : f.app = g.app := funext fun i => LinearMap.ext (h i)
  cases f with
  | mk fa fc =>
    cases g with
    | mk ga gc =>
      have e : fa = ga := ha
      subst ga
      rfl

def stalkFunctor31 (R : Type u) [CommRing R] : OriginalCohCat31 R ⥤ BoundedCoh R where
  obj A := object A.coh
  map f := SYStalk.StalkComplex.morphism f
  map_id A := by
    apply originalStalkChain_ext31
    intro i z
    by_cases hi : i=0
    · subst i
      rfl
    · letI : Subsingleton ((SYStalk.StalkComplex.single A.coh).X i) :=
        SYStalk.StalkComplex.nonzero_degree_trivial A.coh i hi
      exact Subsingleton.elim _ _
  map_comp f g := by
    apply originalStalkChain_ext31
    intro i z
    exact congrArg (fun m => m z) (SYStalk.StalkComplex.morphism_comp_app f g i)

def projectionFunctor31 (S : Singularity k R) : OriginalCohCat31 R ⥤ OriginalTableHZero31 S.model where
  obj A := ⟨S.coh.atModule A.coh⟩
  map f := S.coh.fromMap f
  map_id A := S.coh.one A.coh
  map_comp f g := S.coh.mul f g

theorem projection_map31 (S : Singularity k R) {M N : Coh R} (f : M.M →ₗ[R] N.M) :
    (projectionFunctor31 S).map (show (⟨M⟩ : OriginalCohCat31 R) ⟶ ⟨N⟩ from f) =
      S.coh.fromMap (M:=M) (N:=N) f := rfl

#print axioms OriginalTableHZero31.category31
#print axioms stalkFunctor31
#print axioms projectionFunctor31
#print axioms projection_map31
end OriginalCohCat31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
