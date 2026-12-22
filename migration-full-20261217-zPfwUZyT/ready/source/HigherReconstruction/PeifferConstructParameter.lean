import HigherReconstruction.PeifferTorsion
import HigherReconstruction.PeifferLocalSeries
import HigherReconstruction.PeifferParameter

/-! # The reduced quotient and finite basis built from the closed fibre -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Series
open PowerSeries
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra (O k) A]

variable [Algebra k A] [IsScalarTower k (O k) A]
  [Module.Finite k (A ⧸ atX k A)]

def build (sep : Separated k A) : Parameter k A (Red k A) := by
  letI := Series.isNoetherian k
  letI := finite sep
  letI := red_closed (k:=k) (A:=A)
  exact {
    q := Ideal.Quotient.mkₐ k (torsion k A)
    onto := Ideal.Quotient.mk_surjective
    small := small
    g := algebraMap (O k) A
    scalar := fun _ => rfl
    I := Module.Free.ChooseBasisIndex k (Red k A ⧸ atX k (Red k A))
    basis := freeBasis (separated_red sep) regularX (Module.Free.chooseBasis k _) }

theorem largest (sep : Separated k A) (V : Submodule k A) [Module.Finite k V]
    (stable : ∀ a x, x ∈ V → a*x ∈ V) (x : A) (hx : x ∈ V) :
    ∃ n : ℕ, (X : O k)^n • x = 0 :=
  (qzero x).mp ((build sep).largest V stable hx)

theorem torsion_iff (sep : Separated k A) (x : A) :
    (∃ n : ℕ, (X : O k)^n • x = 0) ↔
      ∃ V : Submodule k A, Module.Finite k V ∧ (∀ a y, y ∈ V → a*y ∈ V) ∧ x ∈ V := by
  constructor
  · intro h
    exact ⟨LinearMap.ker (build sep).q.toLinearMap, (build sep).small,
      fun a y hy => show (build sep).q (a*y) = 0 by
        rw [map_mul,show (build sep).q y = 0 from hy,mul_zero], (qzero x).mpr h⟩
  · rintro ⟨V,fin,stable,hx⟩
    exact largest sep V stable x hx

#print axioms build
#print axioms torsion_iff
end HigherReconstruction.ResidueDual.Series

