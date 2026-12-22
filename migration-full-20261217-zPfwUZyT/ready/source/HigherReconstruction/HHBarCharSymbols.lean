import HigherReconstruction.HHBarCharPath
import HigherReconstruction.HHBarCharPolynomial

/-!
A Taylor coefficient in every arity determines the full bar map.
Use the coordinates directly for exactness in the Hochschild complex.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


namespace Ordered
variable {D : RawDG k g} {s r : ℤ} {x y : L k A}
set_option maxHeartbeats 1100000


def Weight (g : A → ℤ) (p : ℤ) (f : Co k A) : Prop :=
  ∀ w, Grade g (degree g w+p) (f (word w))

def defect (D : RawDG k g) (p : ℤ) (f : Co k A) : Co k A :=
  koszulSign k (p+1) • (f.comp D.b) +
  koszulSign k (p+1) • conv D ((θ g (p+1)).comp corestrict) f -
  conv D ((θ g 1).comp f) corestrict - D.d.comp f

theorem defect_val (D : RawDG k g) (p : ℤ) (f : Co k A) (v : V k A) :
    defect D p f v = koszulSign k (p+1) • f (D.b v) +
      koszulSign k (p+1) • conv D ((θ g (p+1)).comp corestrict) f v -
      conv D ((θ g 1).comp f) corestrict v - D.d (f v) := rfl

theorem defect_symbol (D : RawDG k g) {z : Op k A} (hz : Form g p z) :
    defect D p (corestrict.comp z) = corestrict.comp (D.bar.diff p z) := by
  apply LinearMap.ext
  intro v
  have e : (corestrict.comp (D.bar.diff p z)) v =
      D.project (z v) - koszulSign k p • corestrict (z (D.b v)) := by
    simp only [AlgebraBar.diff_eq,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply,
      map_sub,map_smul]
    rfl
  rw [defect_val,e]
  rw [project_formula,conv_relative _ hz,charge,conv_scale,LinearMap.smul_apply,
    ← neg_sign,neg_smul,neg_smul,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_assoc]
  abel

theorem expand_symbol {f : Co k A} (hf : Weight g p f) :
    ∃ z : Op k A, Form g p z ∧ corestrict.comp z = f := by
  refine ⟨pack g p (fun w => f (word w)),pack_form hf,?_⟩
  apply ext_word
  intro w
  exact congrFun (pack_read g p (fun v => f (word v))) w

def exacts (D : RawDG k g) (p : ℤ) : Submodule k (Co k A) :=
  (D.bar.boundaries p).map (LinearMap.compRight k corestrict |>.comp (D.bar.cycles p).subtype)

theorem is_exact {f : Co k A} :
    f ∈ exacts D p ↔ ∃ z : Op k A, Form g (p-1) z ∧
      corestrict.comp (D.bar.diff (p-1) z) = f := by
  constructor
  · rintro ⟨x,⟨z,hz,e⟩,rfl⟩
    change D.bar.diff (p-1) z = x.val at e
    exact ⟨z,hz,congrArg (fun t : Op k A => corestrict.comp t) e⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨⟨_,D.bar.boundary_mem hz⟩,⟨z,hz,rfl⟩,rfl⟩

theorem symbol_exact (z : D.bar.cycles p) :
    symbol z ∈ exacts D p ↔ D.bar.cls p z = 0 := by
  rw [is_exact,AlgebraBar.cls_zero]
  constructor
  · rintro ⟨a,ha,e⟩
    exact ⟨a,ha,Relative.ext (show Form g p (D.bar.diff (p-1) a) from
      (D.bar.boundary_mem ha).1).2 (show Form g p z.val from z.property.1).2
      rfl (signOp_one _ _) e⟩
  · rintro ⟨a,ha,e⟩
    exact ⟨a,ha,congrArg (fun t : Op k A => corestrict.comp t) e⟩

theorem defect_exact {f : Co k A} (hf : Weight g p f) :
    defect D p f ∈ exacts D (p+1) := by
  obtain ⟨z,hz,rfl⟩ := expand_symbol hf
  rw [is_exact,add_sub_cancel_right,defect_symbol D hz]
  exact ⟨z,hz,rfl⟩

theorem symbol_closed (z : D.bar.cycles p) : defect D p (symbol z) = 0 := by
  have h : Form g p z.val := z.property.1
  rw [symbol,defect_symbol D h,show D.bar.diff p z.val = 0 from z.property.2,LinearMap.comp_zero]

#print axioms symbol_exact
#print axioms defect_exact
#print axioms symbol_closed
end Ordered
end HigherReconstruction.Characteristic.DiagonalBar
