import HigherReconstruction.DiagonalBRTVOriginalTableHZeroLinear31
import HigherReconstruction.DiagonalBRTVOrdinary

/-! Transport the existing coherent projection through a specified
ordinary linear H⁰ functor. This proves the exact scalar, identity
and multiplication fields at generic types before a large chosen
inverse singularity model is substituted. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Projection
open CategoryTheory PointRecovery.Morita
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {C D : PointRecovery.Morita.Category.{u,u,u+1} k}
variable (P : Projection R C)
variable (G : Table.OriginalHZeroObj31 C.dg ⥤ Table.OriginalHZeroObj31 D.dg)
  [G.Additive] [G.Linear k]

private abbrev hZeroProjectionObj31 (A : Coh R) : Table.OriginalHZeroObj31 C.dg := ⟨P.atModule A⟩

def postcomposeExactHZero31 : Projection R D where
  atModule A := (G.obj (hZeroProjectionObj31 P A)).val
  fromMap {A B} :=
    (G.mapAddHom (X:=hZeroProjectionObj31 P A) (Y:=hZeroProjectionObj31 P B)).comp
      (P.fromMap (M:=A) (N:=B))
  scalar {A B} r f := by
    let f' : hZeroProjectionObj31 P A ⟶ hZeroProjectionObj31 P B := P.fromMap (M:=A) (N:=B) f
    change G.map (P.fromMap (M:=A) (N:=B) ((algebraMap k R r) • f)) = r • G.map f'
    exact (congrArg (G.map (X:=hZeroProjectionObj31 P A) (Y:=hZeroProjectionObj31 P B))
      (P.scalar (M:=A) (N:=B) r f)).trans (Functor.map_smul G r f')
  one A := by
    let X := hZeroProjectionObj31 P A
    change G.map (P.fromMap (M:=A) (N:=A) LinearMap.id) = 𝟙 (G.obj X)
    exact (congrArg (G.map (X:=X) (Y:=X)) (P.one A)).trans (G.map_id X)
  mul {A B E} f g := by
    let f' : hZeroProjectionObj31 P A ⟶ hZeroProjectionObj31 P B := P.fromMap (M:=A) (N:=B) f
    let g' : hZeroProjectionObj31 P B ⟶ hZeroProjectionObj31 P E := P.fromMap (M:=B) (N:=E) g
    change G.map (P.fromMap (M:=A) (N:=E) (g.comp f)) = G.map f' ≫ G.map g'
    exact (congrArg (G.map (X:=hZeroProjectionObj31 P A) (Y:=hZeroProjectionObj31 P E))
      (P.mul (M:=A) (N:=B) (T:=E) f g)).trans (G.map_comp f' g')

theorem postcomposeExactHZero_fromMap31 {A B : Coh R} (f : A.M →ₗ[R] B.M) :
    (postcomposeExactHZero31 P G).fromMap (M:=A) (N:=B) f =
      G.map (show hZeroProjectionObj31 P A ⟶ hZeroProjectionObj31 P B from P.fromMap (M:=A) (N:=B) f) :=
  rfl

#print axioms postcomposeExactHZero31
#print axioms postcomposeExactHZero_fromMap31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Projection
end
