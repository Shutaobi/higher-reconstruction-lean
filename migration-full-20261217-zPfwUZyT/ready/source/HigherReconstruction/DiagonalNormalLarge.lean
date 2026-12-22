import HigherReconstruction.DiagonalNormalVectorLift
import HigherReconstruction.DiagonalNormalChain
import HigherReconstruction.DiagonalNormalDirect
/-! Graded normalized bar resolution of the ordinary diagonal.
All outer tensors are unrotated; k-linear maps are not required to be continuous. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open scoped TensorProduct
open Finset HigherReconstruction.ContactFormal.OddLaurent
    HigherReconstruction.ContactFormal.BarAdjacent
variable {k A : Type} [Field k] [Ring A] [Algebra k A] {n : ℕ}
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 125000

namespace Graded
variable {P : Pieces k A} {X Y Z W : Type}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z] [AddCommGroup W] [Module k W]
    {d e p r t : ℤ}

def rightA (n : ℕ) : A →ₗ[k] Module.End k (Outer k A n) where
  toFun b := right n b
  map_add' x y := by
    refine term_ext fun a v b => ?_
    rw [LinearMap.add_apply,right_term,right_term,right_term,mul_add]
    simp only [term,outer,TensorProduct.tmul_add]
  map_smul' c x := by
    refine term_ext fun a v b => ?_
    rw [RingHom.id_apply,LinearMap.smul_apply,right_term,right_term,mul_smul_comm]
    simp only [term,outer,TensorProduct.tmul_smul]

def large (P : Pieces k A) (n : ℕ) : Bimodule P (Outer k A n) where
  G := P.grade n
  direct := P.grading n
  L := left n
  R := rightA n
  oneL := left_one
  oneR := by
    have e : right (k:=k) (A:=A) n 1 = LinearMap.id :=
      term_ext fun a v b => by rw [right_term,mul_one,LinearMap.id_apply]
    exact fun x => LinearMap.congr_fun e x
  mulL := left_mul
  mulR := by
    intro a b
    have e : (right (k:=k) n b).comp (right n a) = right n (a*b) :=
      term_ext fun x v y => by rw [LinearMap.comp_apply,right_term,right_term,right_term,mul_assoc]
    exact fun x => LinearMap.congr_fun e x
  comm := left_right
  memL ha hx := P.left_grade ha hx rfl
  memR ha hx := P.right_grade ha hx rfl

theorem large_pure (P : Pieces k A) (a b : A) (w : Word k A n) :
    (large P n).L a ((large P n).R b (outer 1 w 1)) = outer a w b := by
  change left n a (right n b (outer 1 w 1)) = _
  rw [Small.right_outer,Small.left_outer,mul_one,one_mul]

def largeFrame (P : Pieces k A) (n : ℕ) : Frame (large P n) (Word k A n) where
  gen w := outer 1 w 1
  tag p w := ∃ (e : Fin n → ℤ) (v : Fin n → A),
    (∀ i, v i ∈ P.G (e i)) ∧ width e = p ∧ w = letterTensor v
  deg := by
    rintro q w ⟨e,v,h,rfl,rfl⟩
    exact P.atom P.unit h P.unit (by simp)
  full := by
    intro p U h
    apply Submodule.span_le.mpr
    rintro _ ⟨a,v,b,r,e,s,ha,hv,hb,he,rfl⟩
    specialize h (u:=letterTensor v) ha ⟨e,v,hv,rfl,rfl⟩ hb he
    rw [large_pure] at h
    exact h

def signAt (P : Pieces k A) (d : ℤ) : A →ₗ[k] A := P.byDegree fun r => parity k (d*r)

theorem signAt_apply (P : Pieces k A) {a : A} (ha : a ∈ P.G r) :
    signAt P d a = parity k (d*r) • a := P.weighted _ ha

def pad (N : Bimodule P Y) (d : ℤ) (f : W →ₗ[k] Y) :
    A ⊗[k] (W ⊗[k] A) →ₗ[k] Y :=
  let r : W ⊗[k] A →ₗ[k] Y := TensorProduct.lift (N.R.flip.comp f)
  TensorProduct.lift (((LinearMap.llcomp k (W ⊗[k] A) Y Y).flip r).comp
    (N.L.comp (signAt P d)))

theorem pad_apply (N : Bimodule P Y) (d : ℤ) (f : W →ₗ[k] Y) {a : A}
    (ha : a ∈ P.G r) (w : W) (b : A) : pad N d f (a ⊗ₜ[k] (w ⊗ₜ[k] b)) =
      parity k (d*r) • N.L a (N.R b (f w)) := by
  change N.L (signAt P d a) (N.R b (f w)) = _
  rw [signAt_apply _ ha,map_smul,LinearMap.smul_apply]

theorem large_formula (N : Bimodule P Y) (d : ℤ) (f : Word k A n →ₗ[k] Y) :
    (largeFrame P n).Formula d N (pad N d f) f := by
  intro r a ha b w
  change pad N d f ((large P n).L a ((large P n).R b (outer 1 w 1))) = _
  rw [large_pure]
  exact pad_apply N d f ha w b

theorem large_induces (P : Pieces k A) (n : ℕ) : (largeFrame P n).Induces := by
  intro Y _ _ N d f
  exact ⟨_,large_formula N d (f.comp (outerSlot 1 1))⟩

theorem large_projective (P : Pieces k A) (n : ℕ) : Projective (large P n) :=
  Frame.projective (large_induces P n)

#print axioms large
#print axioms largeFrame
#print axioms pad_apply
#print axioms large_formula
#print axioms large_projective
end Graded
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
