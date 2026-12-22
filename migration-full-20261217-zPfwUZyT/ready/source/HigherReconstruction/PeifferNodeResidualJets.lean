import HigherReconstruction.PeifferNodeEquation
import HigherReconstruction.Spine

/-! # At the node a contact comparison need not be lifted
All variables, even the absent s, are counted. A comparison with h=0 at
each separate finite order forces h'=0 coefficientwise. Compatibility
between orders and choices of square roots of units are unnecessary. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Residual
open PowerSeries
universe u
variable {k : Type u} [Field k]

def split : Spine.Split := ⟨1,1,by decide,1,by decide⟩
theorem dimension : split.dim = 3 := rfl
theorem rank : split.rank = 3 := rfl
theorem num : split.residual = 1 := rfl

theorem same (β : Spine.Split) (d : β.dim=3) (l : split.residual = β.residual) :
    β = split := by
  obtain ⟨a,e,b,n,_⟩ := β
  change 2*a+e+n-1=3 at d
  change 1=n at l
  have h : a=1 := by omega
  have g : e=1 := by omega
  subst a e n
  rfl

def modulus (k : Type u) [Field k] (n : ℕ) : Ideal (O k) := Ideal.span {X^(n+1)}
abbrev Jet (k : Type u) [Field k] (n : ℕ) := O k ⧸ modulus k n
def jet (n : ℕ) : O k →ₐ[k] Jet k n := Ideal.Quotient.mkₐ k _

def Contact (n : ℕ) (f g : O k) : Prop :=
  ∃ (e : Jet k n ≃ₐ[k] Jet k n) (v : (Jet k n)ˣ), jet n g = v.val * e (jet n f)

def Matches (h : O k) : Prop := ∀ n : ℕ, Contact n 0 h ∨ Contact n h 0

theorem jet_zero {n : ℕ} {h : O k} (e : Contact n 0 h ∨ Contact n h 0) : jet n h = 0 := by
  rcases e with ⟨a,v,p⟩|⟨a,v,p⟩
  · rw [p,map_zero,map_zero,mul_zero]
  · rw [map_zero] at p
    apply a.injective
    rw [map_zero]
    apply v.isUnit.mul_right_inj.mp
    rw [mul_zero]
    exact p.symm

theorem vanish {h : O k} (e : Matches h) : h=0 := by
  ext n
  have a : h ∈ modulus k n := (Ideal.Quotient.eq_zero_iff_mem (I:=modulus k n)).mp (jet_zero (e n))
  have b : (X:O k)^(n+1) ∣ h := Ideal.mem_span_singleton.mp a
  rw [map_zero]
  exact X_pow_dvd_iff.mp b n n.lt_succ_self

theorem suffices_zero {h : O k} (e : h=0) : Matches h := by
  intro n
  exact Or.inl ⟨AlgEquiv.refl,1,by rw [e,Units.val_one,one_mul];rfl⟩

#print axioms same
#print axioms vanish
end HigherReconstruction.ResidueDual.Node.Residual
