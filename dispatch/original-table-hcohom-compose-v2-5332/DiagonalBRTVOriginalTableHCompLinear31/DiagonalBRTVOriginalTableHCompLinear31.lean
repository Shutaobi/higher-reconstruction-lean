import HigherReconstruction.DiagonalBRTVOriginalTableClosedCompLinear31

/-! Bundle the original H* composition as a bilinear map using the
literal quotient computation at each representative. Keep each
cls/add or cls/smul transport explicit to prevent simp from undoing
the chosen representative before comp_cls is applied. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita
open DiagonalClasses (cls exacts)
universe u v
variable {k : Type u} [Field k] {S : Type v} (T : Table.{u,u,v} k S)
  {A B C : S} {i j n : ℤ} (e : i+j=n)

theorem actualTableHComp_add_left31 (x x' : T.Hom B C i) (y : T.Hom A B j) :
    T.comp e (x+x') y = T.comp e x y + T.comp e x' y := by
  obtain ⟨a,rfl⟩ := (exacts (T.hom B C) i).mkQ_surjective x
  obtain ⟨a',rfl⟩ := (exacts (T.hom B C) i).mkQ_surjective x'
  obtain ⟨b,rfl⟩ := (exacts (T.hom A B) j).mkQ_surjective y
  calc
    _ = T.comp e (cls (T.hom B C) i (a+a')) (cls (T.hom A B) j b) :=
      congrArg (fun z => T.comp e z (cls (T.hom A B) j b)) (map_add (cls (T.hom B C) i) a a').symm
    _ = cls (T.hom A C) n (T.zcomp e (a+a') b) := T.comp_cls e (a+a') b
    _ = cls (T.hom A C) n (T.zcomp e a b + T.zcomp e a' b) :=
      congrArg (cls (T.hom A C) n) (actualTableZComp_add_left31 T e a a' b)
    _ = cls (T.hom A C) n (T.zcomp e a b) + cls (T.hom A C) n (T.zcomp e a' b) := map_add _ _ _
    _ = _ := congrArg₂ (fun z z' => z+z') (T.comp_cls e a b).symm (T.comp_cls e a' b).symm

theorem actualTableHComp_add_right31 (x : T.Hom B C i) (y y' : T.Hom A B j) :
    T.comp e x (y+y') = T.comp e x y + T.comp e x y' := by
  obtain ⟨a,rfl⟩ := (exacts (T.hom B C) i).mkQ_surjective x
  obtain ⟨b,rfl⟩ := (exacts (T.hom A B) j).mkQ_surjective y
  obtain ⟨b',rfl⟩ := (exacts (T.hom A B) j).mkQ_surjective y'
  calc
    _ = T.comp e (cls (T.hom B C) i a) (cls (T.hom A B) j (b+b')) :=
      congrArg (T.comp e (cls (T.hom B C) i a)) (map_add (cls (T.hom A B) j) b b').symm
    _ = cls (T.hom A C) n (T.zcomp e a (b+b')) := T.comp_cls e a (b+b')
    _ = cls (T.hom A C) n (T.zcomp e a b + T.zcomp e a b') :=
      congrArg (cls (T.hom A C) n) (actualTableZComp_add_right31 T e a b b')
    _ = cls (T.hom A C) n (T.zcomp e a b) + cls (T.hom A C) n (T.zcomp e a b') := map_add _ _ _
    _ = _ := congrArg₂ (fun z z' => z+z') (T.comp_cls e a b).symm (T.comp_cls e a b').symm

theorem actualTableHComp_smul_left31 (r : k) (x : T.Hom B C i) (y : T.Hom A B j) :
    T.comp e (r • x) y = r • T.comp e x y := by
  obtain ⟨a,rfl⟩ := (exacts (T.hom B C) i).mkQ_surjective x
  obtain ⟨b,rfl⟩ := (exacts (T.hom A B) j).mkQ_surjective y
  calc
    _ = T.comp e (cls (T.hom B C) i (r • a)) (cls (T.hom A B) j b) :=
      congrArg (fun z => T.comp e z (cls (T.hom A B) j b)) (map_smul (cls (T.hom B C) i) r a).symm
    _ = cls (T.hom A C) n (T.zcomp e (r • a) b) := T.comp_cls e (r • a) b
    _ = cls (T.hom A C) n (r • T.zcomp e a b) :=
      congrArg (cls (T.hom A C) n) (actualTableZComp_smul_left31 T e r a b)
    _ = r • cls (T.hom A C) n (T.zcomp e a b) := map_smul _ _ _
    _ = _ := congrArg (fun z : T.Hom A C n => r • z) (T.comp_cls e a b).symm

theorem actualTableHComp_smul_right31 (r : k) (x : T.Hom B C i) (y : T.Hom A B j) :
    T.comp e x (r • y) = r • T.comp e x y := by
  obtain ⟨a,rfl⟩ := (exacts (T.hom B C) i).mkQ_surjective x
  obtain ⟨b,rfl⟩ := (exacts (T.hom A B) j).mkQ_surjective y
  calc
    _ = T.comp e (cls (T.hom B C) i a) (cls (T.hom A B) j (r • b)) :=
      congrArg (T.comp e (cls (T.hom B C) i a)) (map_smul (cls (T.hom A B) j) r b).symm
    _ = cls (T.hom A C) n (T.zcomp e a (r • b)) := T.comp_cls e a (r • b)
    _ = cls (T.hom A C) n (r • T.zcomp e a b) :=
      congrArg (cls (T.hom A C) n) (actualTableZComp_smul_right31 T e r a b)
    _ = r • cls (T.hom A C) n (T.zcomp e a b) := map_smul _ _ _
    _ = _ := congrArg (fun z : T.Hom A C n => r • z) (T.comp_cls e a b).symm

def actualTableHCompLinear31 : T.Hom B C i →ₗ[k] T.Hom A B j →ₗ[k] T.Hom A C n where
  toFun a :=
    { toFun := T.comp e a
      map_add' := actualTableHComp_add_right31 T e a
      map_smul' r b := actualTableHComp_smul_right31 T e r a b }
  map_add' a a' := LinearMap.ext fun b => actualTableHComp_add_left31 T e a a' b
  map_smul' r a := LinearMap.ext fun b => actualTableHComp_smul_left31 T e r a b

#print axioms actualTableHComp_add_left31
#print axioms actualTableHComp_add_right31
#print axioms actualTableHComp_smul_left31
#print axioms actualTableHComp_smul_right31
#print axioms actualTableHCompLinear31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
