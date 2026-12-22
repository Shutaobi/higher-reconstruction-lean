import HigherReconstruction.HHBarCharSymbols

/-!
Actual multiplication by a strict constant on the output of a cochain.
It preserves boundaries, with the unsuspended Koszul sign. Only this
operation, not a general Hochschild cup-product theorem, is needed.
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


theorem central (hy : put g s y ∈ D.bar.cycles s) (a : L k A) :
    D.mul y a = D.mul (θ g (s+1) a) y := by
  have h := ((DG.strict_iff D.presentation _ _).mp hy).2.2
  induction a using letter_ind with
  | zero => simp
  | add a b f d => rw [map_add,f,d,map_add,map_add,LinearMap.add_apply]
  | smul r i h => rw [map_smul,h,map_smul,map_smul,LinearMap.smul_apply]
  | basis i =>
    rw [theta_grade _ (atom_grade g i),map_smul,LinearMap.smul_apply]
    exact h i

theorem conv_compare {f h u w : Co k A} {t : Module.End k (L k A)}
    (e : ∀ a b, D.mul (f a) (h b) = t (D.mul (u a) (w b))) :
    conv D f h = t.comp (conv D u w) := by
  have h : (TensorProduct.lift D.mul).comp (TensorProduct.map f h) =
      t.comp ((TensorProduct.lift D.mul).comp (TensorProduct.map u w)) := by
    apply TensorProduct.ext'
    intro a b
    simp only [LinearMap.comp_apply,TensorProduct.map_tmul,TensorProduct.lift.tmul,e]
  rw [conv,conv,← LinearMap.comp_assoc,h,LinearMap.comp_assoc,LinearMap.comp_assoc]

theorem shifted_front (hy : put g s y ∈ D.bar.cycles s) (p : ℤ) (f : Co k A) :
    conv D ((θ g (s+1+p+1)).comp corestrict) ((D.mul y).comp f) =
      (D.mul y).comp (conv D ((θ g (p+1)).comp corestrict) f) := by
  apply conv_compare
  intro a b
  simp only [LinearMap.comp_apply]
  rw [show s+1+p+1=s+1+(p+1) by omega,theta_add,← D.assoc,← central hy,D.assoc]

theorem shifted_back (D : RawDG k g) (f : Co k A) (hy : Grade g s y) :
    conv D ((θ g 1).comp ((D.mul y).comp f)) corestrict =
      (koszulSign k (s+1) • D.mul y).comp (conv D ((θ g 1).comp f) corestrict) := by
  apply conv_compare
  intro a b
  simp only [LinearMap.comp_apply]
  rw [theta_mul,theta_grade _ hy,one_mul,map_smul,LinearMap.smul_apply,map_smul,
    LinearMap.smul_apply,D.assoc,LinearMap.smul_apply]

theorem shifted_defect (hy : put g s y ∈ D.bar.cycles s) (p : ℤ) (f : Co k A) :
    defect D (s+1+p) ((D.mul y).comp f) =
      (koszulSign k (s+1) • D.mul y).comp (defect D p f) := by
  have h := (DG.strict_iff D.presentation _ _).mp hy
  have hd : D.d y = 0 := h.2.1
  apply LinearMap.ext
  intro v
  rw [defect_val,shifted_front hy,shifted_back D _ (show Grade g s y from h.1),
    LinearMap.comp_apply (koszulSign k (s+1) • D.mul y) (defect D p f),
    defect_val]
  simp only [LinearMap.comp_apply,LinearMap.smul_apply,leibniz,hd,map_zero,LinearMap.zero_apply,
    zero_add,theta_grade 1 (show Grade g s y from h.1),one_mul,map_smul,map_add,map_sub,
    smul_comm (koszulSign k (s+1)) (koszulSign k (p+1)),show s+1+p+1=s+1+(p+1) by omega,koszulSign_add (s+1) (p+1),mul_smul]

theorem shifted_weight (D : RawDG k g) (hy : Grade g s y) {f : Co k A} (hf : Weight g p f) :
    Weight g (s+1+p) ((D.mul y).comp f) := by
  intro w
  rw [LinearMap.comp_apply,show degree g w + (s+1+p)=s+(degree g w+p)+1 by omega]
  exact graded_mul D hy (hf w)

theorem shifted_exact (hy : put g s y ∈ D.bar.cycles s) {f : Co k A}
    (hf : f ∈ exacts D p) : (D.mul y).comp f ∈ exacts D (s+1+p) := by
  obtain ⟨z,hz,rfl⟩ := is_exact.mp hf
  have gy : Grade g s y := ((DG.strict_iff D.presentation _ _).mp hy).1
  have gg : Weight g (p-1) (corestrict.comp z) := hz.read_grade
  have e := defect_exact (D:=D) (shifted_weight D gy gg)
  rw [show s+1+(p-1)+1=s+1+p by omega,shifted_defect hy,defect_symbol D hz,
    LinearMap.smul_comp] at e
  have j := Submodule.smul_mem _ (koszulSign k (s+1)) e
  rw [smul_smul,sign_square,one_smul] at j
  exact j

#print axioms shifted_defect
#print axioms shifted_exact
end Ordered
end HigherReconstruction.Characteristic.DiagonalBar
