import HigherReconstruction.DiagonalMoritaCompose

/-! Bilinearity of the actual closed composition of the supplied
table in all degrees, on its original cycle subtypes. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita
universe u v
variable {k : Type u} [Field k] {S : Type v} (T : Table.{u,u,v} k S)
  {A B C : S} {i j n : ℤ} (e : i+j=n)

theorem actualTableZComp_add_left31 (x x' : T.ZMap B C i) (y : T.ZMap A B j) :
    T.zcomp e (x+x') y = T.zcomp e x y + T.zcomp e x' y := by
  apply Subtype.ext
  exact congrArg (fun F : (T.hom A B).X j →ₗ[k] (T.hom A C).X n => F y.val)
    (map_add (T.m e) x.val x'.val)

theorem actualTableZComp_add_right31 (x : T.ZMap B C i) (y y' : T.ZMap A B j) :
    T.zcomp e x (y+y') = T.zcomp e x y + T.zcomp e x y' := by
  apply Subtype.ext
  exact map_add (T.m e x.val) y.val y'.val

theorem actualTableZComp_smul_left31 (r : k) (x : T.ZMap B C i) (y : T.ZMap A B j) :
    T.zcomp e (r • x) y = r • T.zcomp e x y := by
  apply Subtype.ext
  exact congrArg (fun F : (T.hom A B).X j →ₗ[k] (T.hom A C).X n => F y.val)
    (map_smul (T.m e) r x.val)

theorem actualTableZComp_smul_right31 (r : k) (x : T.ZMap B C i) (y : T.ZMap A B j) :
    T.zcomp e x (r • y) = r • T.zcomp e x y := by
  apply Subtype.ext
  exact map_smul (T.m e x.val) r y.val

#print axioms actualTableZComp_add_left31
#print axioms actualTableZComp_add_right31
#print axioms actualTableZComp_smul_left31
#print axioms actualTableZComp_smul_right31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
