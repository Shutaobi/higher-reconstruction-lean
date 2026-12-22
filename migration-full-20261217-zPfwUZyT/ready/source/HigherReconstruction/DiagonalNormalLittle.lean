import HigherReconstruction.DiagonalNormalLarge
import HigherReconstruction.DiagonalNormalHomogeneous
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

open Small
variable {I : Type} [Fintype I]

def actionL (I : Type) [Fintype I] (n : ℕ) : A →ₗ[k] Module.End k (Space k A I n) where
  toFun a := actL n a
  map_add' x y := by
    refine space_ext fun m a b => ?_
    rw [LinearMap.add_apply,actL_single,actL_single,actL_single,add_mul]
    simp only [← unit_single,TensorProduct.add_tmul,map_add]
  map_smul' c x := by
    refine space_ext fun m a b => ?_
    rw [RingHom.id_apply,LinearMap.smul_apply,actL_single,actL_single,smul_mul_assoc]
    rw [← unit_single,TensorProduct.smul_tmul,TensorProduct.tmul_smul,map_smul,unit_single]

def actionR (I : Type) [Fintype I] (n : ℕ) : A →ₗ[k] Module.End k (Space k A I n) where
  toFun b := actR n b
  map_add' x y := by
    refine space_ext fun m a b => ?_
    rw [LinearMap.add_apply,actR_single,actR_single,actR_single,mul_add]
    simp only [← unit_single,TensorProduct.tmul_add,map_add]
  map_smul' c x := by
    refine space_ext fun m a b => ?_
    rw [RingHom.id_apply,LinearMap.smul_apply,actR_single,actR_single,mul_smul_comm]
    simp only [← unit_single,TensorProduct.tmul_smul,map_smul]

def little (P : Pieces k A) (I : Type) [Fintype I] (n : ℕ) : Bimodule P (Space k A I n) where
  G := grade P n
  direct := grading P n
  L := actionL I n
  R := actionR I n
  oneL := by
    have e : actL (k:=k) (A:=A) (I:=I) n 1 = LinearMap.id :=
      space_ext fun m a b => by rw [actL_single,one_mul,LinearMap.id_apply]
    exact fun x => LinearMap.congr_fun e x
  oneR := by
    have e : actR (k:=k) (A:=A) (I:=I) n 1 = LinearMap.id :=
      space_ext fun m a b => by rw [actR_single,mul_one,LinearMap.id_apply]
    exact fun x => LinearMap.congr_fun e x
  mulL := by
    intro a b
    have e : (actL (k:=k) (I:=I) n a).comp (actL n b) = actL n (a*b) :=
      space_ext fun m x y => by rw [LinearMap.comp_apply,actL_single,actL_single,actL_single,mul_assoc]
    exact fun x => LinearMap.congr_fun e x
  mulR := by
    intro a b
    have e : (actR (k:=k) (I:=I) n b).comp (actR n a) = actR n (a*b) :=
      space_ext fun m x y => by rw [LinearMap.comp_apply,actR_single,actR_single,actR_single,mul_assoc]
    exact fun x => LinearMap.congr_fun e x
  comm := by
    intro a b
    have e : (actL (k:=k) (I:=I) n a).comp (actR n b) = (actR n b).comp (actL n a) :=
      space_ext fun m x y => by
        rw [LinearMap.comp_apply,LinearMap.comp_apply,actL_single,actR_single,actL_single,actR_single]
    exact fun x => LinearMap.congr_fun e x
  memL ha hx := actL_grade P ha hx rfl
  memR ha hx := actR_grade P ha hx rfl

theorem little_pure (P : Pieces k A) (a b : A) (m : Cell I n) :
    (little P I n).L a ((little P I n).R b (single m 1 1)) = single m a b := by
  change actL n a (actR n b (single m 1 1)) = _
  rw [actR_single,actL_single,mul_one,one_mul]

def littleFrame (P : Pieces k A) (I : Type) [Fintype I] (n : ℕ) :
    Frame (little P I n) (Cell I n) where
  gen m := single m 1 1
  tag p m := (m.count none:ℤ) = p
  deg := by rintro q m rfl;exact single_grade P m P.unit P.unit (by simp)
  full := by
    intro p U h
    apply Submodule.span_le.mpr
    rintro _ ⟨m,a,b,r,s,ha,hb,he,rfl⟩
    specialize h (u:=m) ha rfl hb he
    rw [little_pure] at h
    exact h

def padCell (N : Bimodule P Y) (d : ℤ) (w : Cell I n → Y) : Space k A I n →ₗ[k] Y :=
  extend fun m => TensorProduct.lift (((LinearMap.llcomp k A Y Y).flip (N.R.flip (w m))).comp
    (N.L.comp (signAt P d)))

theorem padCell_apply (N : Bimodule P Y) (d : ℤ) (w : Cell I n → Y) {a : A}
    (ha : a ∈ P.G r) (m : Cell I n) (b : A) : padCell N d w (single m a b) =
      parity k (d*r) • N.L a (N.R b (w m)) := by
  rw [padCell,extend_single]
  change N.L (signAt P d a) (N.R b (w m)) = _
  rw [signAt_apply _ ha,map_smul,LinearMap.smul_apply]

theorem little_formula (N : Bimodule P Y) (d : ℤ) (w : Cell I n → Y) :
    (littleFrame P I n).Formula d N (padCell N d w) w := by
  intro r a ha b m
  change padCell N d w ((little P I n).L a ((little P I n).R b (single m 1 1))) = _
  rw [little_pure]
  exact padCell_apply N d w ha m b

theorem little_induces (P : Pieces k A) (I : Type) [Fintype I] (n : ℕ) :
    (littleFrame P I n).Induces := by
  intro Y _ _ N d f
  exact ⟨_,little_formula N d (fun m : Cell I n => f (single m 1 1))⟩

theorem little_projective (P : Pieces k A) (I : Type) [Fintype I] (n : ℕ) :
    Projective (little P I n) :=
  Frame.projective (little_induces P I n)

#print axioms little
#print axioms littleFrame
#print axioms padCell_apply
#print axioms little_formula
#print axioms little_projective
end Graded
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
