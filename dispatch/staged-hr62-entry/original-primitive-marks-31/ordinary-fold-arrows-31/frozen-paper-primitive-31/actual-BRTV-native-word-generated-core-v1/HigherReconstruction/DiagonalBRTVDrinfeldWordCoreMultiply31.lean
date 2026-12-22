import HigherReconstruction.DiagonalBRTVDrinfeldWordCoreComplex31

/-! Actual graded multiplication on the generated core is restriction of
the old multiplication, with both linear arguments and no new relations. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
open DiagonalTower (Cochain Chain)
open DiagonalWeights (twist)
universe u v w t
variable {k : Type u} [Field k] {X : Type w}
variable {L : Table.{u,v,w} k X} {Acy : X → Prop}
variable (Q : ExactDrinfeldFreeModel31.{u,v,w,t} L Acy)

def wordCoreMul31 {A B C : X} {p q n : ℤ} (e : p+q=n) :
    (Q.wordCoreHom31 B C).X p →ₗ[k] (Q.wordCoreHom31 A B).X q →ₗ[k]
      (Q.wordCoreHom31 A C).X n where
  toFun x := {
    toFun y := ⟨Q.dg.m e x.val y.val,
      ActualWordGenerated31.comp e x.property y.property⟩
    map_add' y z := Subtype.ext (map_add (Q.dg.m e x.val) y.val z.val)
    map_smul' a y := Subtype.ext (map_smul (Q.dg.m e x.val) a y.val) }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    exact congrArg (fun g : (Q.dg.hom A B).X q →ₗ[k] (Q.dg.hom A C).X n => g z.val)
      (map_add (Q.dg.m e) x.val y.val)
  map_smul' a x := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    exact congrArg (fun g : (Q.dg.hom A B).X q →ₗ[k] (Q.dg.hom A C).X n => g z.val)
      (map_smul (Q.dg.m e) a x.val)

theorem wordCoreMul_read31 {A B C : X} {p q n : ℤ} (e : p+q=n)
    (x : (Q.wordCoreHom31 B C).X p) (y : (Q.wordCoreHom31 A B).X q) :
    (Q.wordCoreMul31 e x y).val = Q.dg.m e x.val y.val := rfl

#print axioms wordCoreMul31
#print axioms wordCoreMul_read31
end HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
end
