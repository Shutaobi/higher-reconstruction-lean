import HigherReconstruction.DiagonalBRTVOriginalTableClosedCompLinear31

/-! Bundle the actual original H* composition as a bilinear map.
The four laws are descended along the genuinely given cycle quotient
and the already proved comp_cls, not via a formality replacement. -/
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
  rw [← map_add (cls (T.hom B C) i)]
  simp only [T.comp_cls,actualTableZComp_add_left31,map_add]

theorem actualTableHComp_add_right31 (x : T.Hom B C i) (y y' : T.Hom A B j) :
    T.comp e x (y+y') = T.comp e x y + T.comp e x y' := by
  obtain ⟨a,rfl⟩ := (exacts (T.hom B C) i).mkQ_surjective x
  obtain ⟨b,rfl⟩ := (exacts (T.hom A B) j).mkQ_surjective y
  obtain ⟨b',rfl⟩ := (exacts (T.hom A B) j).mkQ_surjective y'
  rw [← map_add (cls (T.hom A B) j)]
  simp only [T.comp_cls,actualTableZComp_add_right31,map_add]

theorem actualTableHComp_smul_left31 (r : k) (x : T.Hom B C i) (y : T.Hom A B j) :
    T.comp e (r • x) y = r • T.comp e x y := by
  obtain ⟨a,rfl⟩ := (exacts (T.hom B C) i).mkQ_surjective x
  obtain ⟨b,rfl⟩ := (exacts (T.hom A B) j).mkQ_surjective y
  have ha : cls (T.hom B C) i (r • a) = r • cls (T.hom B C) i a :=
    map_smul (cls (T.hom B C) i) r a
  rw [← ha]
  simp only [T.comp_cls,actualTableZComp_smul_left31,map_smul]

theorem actualTableHComp_smul_right31 (r : k) (x : T.Hom B C i) (y : T.Hom A B j) :
    T.comp e x (r • y) = r • T.comp e x y := by
  obtain ⟨a,rfl⟩ := (exacts (T.hom B C) i).mkQ_surjective x
  obtain ⟨b,rfl⟩ := (exacts (T.hom A B) j).mkQ_surjective y
  have hb : cls (T.hom A B) j (r • b) = r • cls (T.hom A B) j b :=
    map_smul (cls (T.hom A B) j) r b
  rw [← hb]
  simp only [T.comp_cls,actualTableZComp_smul_right31,map_smul]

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
