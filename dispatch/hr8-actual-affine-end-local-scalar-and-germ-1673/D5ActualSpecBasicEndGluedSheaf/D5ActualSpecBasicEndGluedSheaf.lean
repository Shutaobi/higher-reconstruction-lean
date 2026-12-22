import D5ActualSpecBasicEndGluedLinear

/-! Natural actual sheaf maps obtained from compatible End readings on
the genuine principal opens of one fixed affine module sheaf. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine.NativeSpecBasicEndFamily
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {A : CommRingCat.{u}} {T : (Spec A).Modules}
variable (e : NativeSpecBasicEndFamily A T)

theorem gluedValue_natural (U V : (Spec A).Opens) (h : V ≤ U) (x : chartSections U T) :
    e.gluedValue V (nativeActualSectionsRestriction U V h T x) =
      nativeActualSectionsRestriction U V h T (e.gluedValue U x) := by
  apply nativeSpec_actualSection_eq_of_basicBelow A T V
  intro i
  let W := nativeSpecBasicOpen A i.val
  let j : nativeSpecBasicBelow A U := ⟨i.val, i.property.trans h⟩
  let r := nativeActualSectionsRestriction V W i.property T
  let p := nativeActualSectionsRestriction U V h T
  let q := nativeActualSectionsRestriction U W j.property T
  change r (e.gluedValue V (p x)) = r (p (e.gluedValue U x))
  have read (y : chartSections U T) : q y = r (p y) :=
    nativeActualSectionsRestriction_comp_apply U V W h i.property T y
  calc
    _ = e.on i.val (r (p x)) := e.gluedValue_reads V (p x) i
    _ = e.on j.val (q x) := congrArg (e.on i.val) (read x).symm
    _ = q (e.gluedValue U x) := (e.gluedValue_reads U x j).symm
    _ = _ := read (e.gluedValue U x)

def gluedSheafEnd : T ⟶ T where
  val :=
    { app := fun U => ModuleCat.ofHom (e.gluedLinear (unop U))
      naturality := by
        intro U V f
        apply ConcreteCategory.hom_ext
        intro x
        have h := e.gluedValue_natural (unop U) (unop V) f.unop.le x
        have hf : (homOfLE (show unop V ≤ unop U from f.unop.le)).op = f :=
          Subsingleton.elim _ _
        simp only [nativeActualSectionsRestriction_apply, hf] at h
        exact h }

theorem gluedSheafEnd_reads_basic (a : A) (x : chartSections (nativeSpecBasicOpen A a) T) :
    evalLinear (nativeSpecBasicOpen A a) T e.gluedSheafEnd x = e.on a x := by
  let W := nativeSpecBasicOpen A a
  let i : nativeSpecBasicBelow A W := ⟨a, le_rfl⟩
  have idRead (z : chartSections W T) : nativeActualSectionsRestriction W W le_rfl T z = z := by
    change T.val.presheaf.map (homOfLE (le_rfl : W ≤ W)).op z = z
    have h : (homOfLE (le_rfl : W ≤ W)).op = 𝟙 (op W) := Subsingleton.elim _ _
    simp only [h, T.val.presheaf.map_id, ConcreteCategory.id_apply]
  have h := e.gluedValue_reads W x i
  change nativeActualSectionsRestriction W W le_rfl T (e.gluedValue W x) =
    e.on a (nativeActualSectionsRestriction W W le_rfl T x) at h
  change e.gluedValue W x = e.on a x
  simpa only [idRead] using h

#print axioms gluedValue_natural
#print axioms gluedSheafEnd
#print axioms gluedSheafEnd_reads_basic

end HigherReconstruction.D5ActualAffine.NativeSpecBasicEndFamily
end
