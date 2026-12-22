import HigherReconstruction.D5GeoExtTwoUnique

/-! Endomorphisms act contravariantly on the literal Ext² cokernel.
This is specified on every choice of double lift, not merely on a
chosen resolution map. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Odd
namespace ExtTwo
open FiniteQuotient.Recognition.Periodic
universe u
variable {R X Y Z P Q : Type u} [CommRing R]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
    [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    (l : Slice R Y P X) (r : Slice R Z Q Y)
set_option maxHeartbeats 300000

open Fibre.Through

def pre (z : Module.End R Z) : Module.End R (Z →ₗ[R] R) where
  toFun x := x.comp z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem preserves {z : Module.End R Z} {b : Module.End R Y} (h : Lifts r b z) :
    LinearMap.range (restrict R r.i) ≤ (LinearMap.range (restrict R r.i)).comap (pre z) := by
  obtain ⟨g,_,hg⟩ := h
  rintro _ ⟨y,rfl⟩
  refine ⟨y.comp g,?_⟩
  change (y.comp g).comp r.i=(y.comp r.i).comp z
  rw [LinearMap.comp_assoc,hg,LinearMap.comp_assoc]

def induced {a : Module.End R X} {z : Module.End R Z} (h : Twice l r a z) :
    Module.End R (Cokernel r) :=
  (LinearMap.range (restrict R r.i)).mapQ _ (pre z) (by
    obtain ⟨_,_,h⟩ := h
    exact preserves r h)

theorem induced_apply {a : Module.End R X} {z : Module.End R Z} (h : Twice l r a z)
    (x : Z →ₗ[R] R) : induced l r h (cl r x)=cl r (x.comp z) := rfl

variable [Module.Projective R P] [Module.Projective R Q]

def contra (a : Module.End R X) : Module.End R (Cokernel r) :=
  induced l r (Classical.choose_spec (twice l r a))

theorem contra_apply {a : Module.End R X} {z : Module.End R Z} (h : Twice l r a z)
    (x : Z →ₗ[R] R) : contra l r a (cl r x)=cl r (x.comp z) :=
  (Classical.choose_spec (twice l r a)).congr h x

theorem contra_id (v : Cokernel r) : contra l r LinearMap.id v=v := by
  obtain ⟨x,rfl⟩ := cl_onto r v
  exact contra_apply l r Twice.id x

theorem contra_comp (a b : Module.End R X) (v : Cokernel r) :
    contra l r (a.comp b) v=contra l r b (contra l r a v) := by
  obtain ⟨x,rfl⟩ := cl_onto r v
  obtain ⟨z,h⟩ := twice l r a
  obtain ⟨w,k⟩ := twice l r b
  rw [contra_apply l r (h.compose k),contra_apply l r h,contra_apply l r k,LinearMap.comp_assoc]

theorem contra_add (a b : Module.End R X) (v : Cokernel r) :
    contra l r (a+b) v=contra l r a v+contra l r b v := by
  obtain ⟨x,rfl⟩ := cl_onto r v
  obtain ⟨z,h⟩ := twice l r a
  obtain ⟨w,k⟩ := twice l r b
  rw [contra_apply l r (h.plus k),contra_apply l r h,contra_apply l r k,LinearMap.comp_add,map_add]

theorem contra_smul (c : R) (a : Module.End R X) (v : Cokernel r) :
    contra l r (c • a) v=c • contra l r a v := by
  obtain ⟨x,rfl⟩ := cl_onto r v
  obtain ⟨z,h⟩ := twice l r a
  rw [contra_apply l r (h.linear c),contra_apply l r h,LinearMap.comp_smul,map_smul]


end ExtTwo
end Odd
end HigherReconstruction.D5Contact.Formal.Geometry
