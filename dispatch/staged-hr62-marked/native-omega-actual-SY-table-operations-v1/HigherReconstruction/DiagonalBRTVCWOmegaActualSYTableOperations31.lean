import HigherReconstruction.DiagonalBRTVCWOmegaCupAssocFull31
import HigherReconstruction.DiagonalBRTVCWOmegaCupTotalLeibniz31
import HigherReconstruction.DiagonalMoritaTable

/-! The genuine full CW singular Hom cup, converted to the argument
order of Morita.Table. These are degree casts only; the underlying
cochain spaces and all maps are the actual original direct limits. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open BoundedSingularHom (Limit differential)
open BoundedExterior (exteriorSign)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C D : BoundedCoh R}

private def actualSYOrderedM31 {p q n : ℤ} (e : q+p=n) :
    Limit k B C p →ₗ[k] Limit k A B q →ₗ[k] Limit k A C n := by
  cases e
  exact (boundedCupFull31 k (A:=A) (B:=B) (C:=C) q p).flip

def actualSYTableM31 {p q n : ℤ} (e : p+q=n) :
    Limit k B C p →ₗ[k] Limit k A B q →ₗ[k] Limit k A C n :=
  actualSYOrderedM31 k ((add_comm q p).trans e)

private theorem actualSYOrderedM31_apply {p q n : ℤ} (e : q+p=n)
    (x : Limit k B C p) (y : Limit k A B q) :
    actualSYOrderedM31 k e x y = omegaFullDegree31 k A C e (boundedCupFull31 k q p y x) := by
  cases e
  rfl

theorem actualSYTableM31_apply {p q n : ℤ} (e : p+q=n)
    (x : Limit k B C p) (y : Limit k A B q) :
    actualSYTableM31 k e x y =
      omegaFullDegree31 k A C ((add_comm q p).trans e) (boundedCupFull31 k q p y x) :=
  actualSYOrderedM31_apply k ((add_comm q p).trans e) x y

theorem omegaFullDegree_comp31 {p q r : ℤ} (e : p=q) (h : q=r) (x : Limit k A B p) :
    omegaFullDegree31 k A B h (omegaFullDegree31 k A B e x) =
      omegaFullDegree31 k A B (e.trans h) x := by
  cases e
  cases h
  rfl

theorem omegaFullDegree_diff31 {p q : ℤ} (e : p=q) (x : Limit k A B p) :
    differential k A B q (omegaFullDegree31 k A B e x) =
      omegaFullDegree31 k A B (congrArg (fun j : ℤ => j+1) e) (differential k A B p x) := by
  cases e
  rfl

theorem cupFull_transport_left31 {p p' : ℤ} (q : ℤ) (e : p=p')
    (x : Limit k A B p) (y : Limit k B C q) :
    boundedCupFull31 k p' q (omegaFullDegree31 k A B e x) y =
      omegaFullDegree31 k A C (congrArg (fun j : ℤ => j+q) e) (boundedCupFull31 k p q x y) := by
  cases e
  rfl

theorem cupFull_transport_right31 (p : ℤ) {q q' : ℤ} (e : q=q')
    (x : Limit k A B p) (y : Limit k B C q) :
    boundedCupFull31 k p q' x (omegaFullDegree31 k B C e y) =
      omegaFullDegree31 k A C (congrArg (fun j : ℤ => p+j) e) (boundedCupFull31 k p q x y) := by
  cases e
  rfl

theorem actualSYTableM31_assoc {p q r n t : ℤ} (e : p+q=n) (h : n+r=t)
    (x : Limit k C D p) (y : Limit k B C q) (z : Limit k A B r) :
    actualSYTableM31 k h (actualSYTableM31 k e x y) z =
      actualSYTableM31 k (show p+(q+r)=t by omega) x (actualSYTableM31 k rfl y z) := by
  subst n
  subst t
  simp only [actualSYTableM31_apply,cupFull_transport_right31,cupFull_transport_left31,omegaFullDegree_comp31]
  rw [← boundedCupFull_assoc31 k r q p z y x,omegaFullDegree_comp31]

theorem actualSY_sign_twist31 (p q : ℤ) (x : Limit k A B q) :
    exteriorSign k p • x = DiagonalWeights.twist p x := by
  by_cases h : p%2=0
  · rw [exteriorSign,DiagonalWeights.twist,if_pos h,if_pos h,one_smul]
  · rw [exteriorSign,DiagonalWeights.twist,if_neg h,if_neg h,neg_one_smul]

theorem actualSYTableM31_leibniz {p q n : ℤ} (e : p+q=n)
    (x : Limit k B C p) (y : Limit k A B q) :
    differential k A C n (actualSYTableM31 k e x y) =
    actualSYTableM31 k (show p+1+q=n+1 by omega) (differential k B C p x) y +
      DiagonalWeights.twist p
        (actualSYTableM31 k (show p+(q+1)=n+1 by omega) x (differential k A B q y)) := by
  subst n
  simp only [actualSYTableM31_apply,omegaFullDegree_diff31]
  rw [boundedCupFull_leibniz31 k q p y x,map_add,map_smul]
  simp only [omegaFullDegree_comp31,actualSY_sign_twist31]

#print axioms actualSYTableM31_apply
#print axioms actualSYTableM31_assoc
#print axioms actualSYTableM31_leibniz
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
