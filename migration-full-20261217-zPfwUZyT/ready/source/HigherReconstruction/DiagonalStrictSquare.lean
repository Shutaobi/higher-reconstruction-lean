import HigherReconstruction.DiagonalStrictInverse

/-!
The first correction Q sends cycles modulo f to boundaries modulo f;
the second correction Q² takes values in the image of f itself.
-/
noncomputable section
namespace HigherReconstruction.Characteristic
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open scoped TensorProduct
variable {k A B : Type*} [Field k] {g : A → ℤ} {h : B → ℤ} {p q r : ℤ}
variable {X : AlgebraBar k g} {Y : AlgebraBar k h}
open DiagonalBar
open BarArrow
variable {D : RawDG k g} {E : RawDG k h} {n : ℕ}
namespace StrictDG
variable (f : StrictDG D E)
namespace Inverse
variable {f : StrictDG D E} (J : Inverse f)

def Q : L k B →ₗ[k] L k B := LinearMap.id - E.d.comp J.R - J.R.comp E.d

theorem eqQ (x : L k B) :
    J.Q x = x - E.d (J.R x) - J.R (E.d x) := rfl

theorem gradeQ {x : L k B} (hx : Grade h p x) : Grade h p (J.Q x) := by
  have u := graded_d E (J.grade hx)
  have v := J.grade (graded_d E hx)
  rw [sub_add_cancel] at u
  rw [add_sub_cancel_right] at v
  exact sub_grade (sub_grade hx u) v

theorem fixed (x : L k A) : J.Q (f.f x) = f.f x := by
  rw [J.eqQ,J.vanish,map_zero,f.chain,J.vanish,sub_zero,sub_zero]

theorem chain (x : L k B) : E.d (J.Q x) = J.Q (E.d x) := by
  rw [J.eqQ,map_sub,map_sub,E.sq,sub_zero,J.eqQ,E.sq,map_zero,sub_zero]

theorem bd (x : L k B) : J.Q (E.d x) ∈ LinearMap.range f.f := by
  rw [J.eqQ,E.sq,map_zero,sub_zero]
  exact J.inner x

theorem square (he : f.RelativeExact) (x : L k B) :
    J.Q (J.Q x) ∈ LinearMap.range f.f := by
  induction x using letter_ind with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add]; exact (LinearMap.range f.f).add_mem ha hb
  | smul c i ih => rw [map_smul,map_smul]; exact (LinearMap.range f.f).smul_mem _ ih
  | basis i =>
    have e := he (J.gradeQ (atom_grade h i)) (by rw [J.chain]; exact J.bd _)
    obtain ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,eq⟩ := Submodule.mem_sup.mp e
    rw [← eq,map_add,J.fixed]
    exact (LinearMap.range f.f).add_mem ⟨a,rfl⟩ (J.bd b)

#print axioms square
end Inverse
end StrictDG
end HigherReconstruction.Characteristic
end
