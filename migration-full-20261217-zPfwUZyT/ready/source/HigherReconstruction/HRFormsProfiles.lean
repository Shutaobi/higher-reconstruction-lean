import HigherReconstruction.HRFormsCompleted

/-!
Fixed total cochain degrees, not fixed exterior degrees.  For output
exterior degree f the only profiles needed are nonnegative tuples with sum f.
Their index is independent of simplex dimension. Thus face/degeneracy
naturality holds without exchanging an infinite sum with a pullback.
-/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
set_option maxHeartbeats 540000
set_option synthInstance.maxHeartbeats 180000
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I]
variable {P : Palette k I} {W r m n l f : ℕ}

abbrev Profiles (r f : ℕ) := {u : Fin r → Fin (f+1) // ∑ i, (u i).val = f}
def extDegrees (u : Profiles r f) : Fin r → ℤ := fun i => ((u.val i).val:ℤ)

theorem ext_sum (u : Profiles r f) : (∑ i, extDegrees u i) = (f:ℤ) := by
  simpa only [extDegrees,Nat.cast_sum] using congrArg (fun j : ℕ => (j : ℤ)) u.property

theorem profiles_complete (e : Fin r → ℕ) (he : ∑ i, e i = f) :
    ∃! u : Profiles r f, ∀ i, (u.val i).val = e i := by
  have h (i : Fin r) : e i < f + 1 := by
    have hi := Finset.single_le_sum (f:=e) (fun i _ => Nat.zero_le (e i)) (Finset.mem_univ i)
    omega
  refine ⟨⟨fun i => ⟨e i,h i⟩,he⟩,fun _ => rfl,?_⟩
  intro u hu
  exact Subtype.ext (funext fun i => Fin.ext (hu i))

theorem profile_sum (t : Fin r → ℤ) (u : Profiles r f) :
    (∑ i, (t - extDegrees u) i) = (∑ i, t i) - f := by
  simp only [Pi.sub_apply,Finset.sum_sub_distrib,ext_sum]

abbrev towerIn (k I : Type) [Field k] [DecidableEq I] (W : ℕ) (p : ℤ) :=
  (vectors k I W p).G
abbrev downIn (k I : Type) [Field k] [DecidableEq I] (W : ℕ) (p : ℤ) :=
  (vectors k I W p).down
abbrev towerOut (P : Palette k I) (W : ℕ) (p : ℤ) := (arrays P W p).G
abbrev downOut (P : Palette k I) (W : ℕ) (p : ℤ) := (arrays P W p).down

abbrev InputGrade (k I : Type) [Field k] [DecidableEq I] (W : ℕ) (p : ℤ) (n e : ℕ) :=
  ↥(coherent (towerIn k I W (p-e)) (downIn k I W (p-e)) (piece k n e))

abbrev TotalInputs (k I : Type) [Field k] [DecidableEq I] (W : ℕ)
    (t : Fin r → ℤ) (n : ℕ) (i : Fin r) :=
  (e : ℕ) → InputGrade k I W (t i) n e

abbrev OutDegree (P : Palette k I) (W : ℕ) (p : ℤ) (n : ℕ) :=
  ↥(coherent (towerOut P W p) (downOut P W p) (Forms k n))

def alignOut (P : Palette k I) (W n : ℕ) {p q : ℤ} (eq : p=q) :
    OutDegree P W p n →ₗ[k] OutDegree P W q n := by
  subst q; exact LinearMap.id

theorem alignOut_pull {p q : ℤ} (eq : p=q) (θ : Fin (l+1) → Fin (n+1))
    (x : OutDegree P W p n) :
    changeForm (towerOut P W q) (downOut P W q) (pull k θ).toLinearMap
      (alignOut P W n eq x) =
    alignOut P W l eq
      (changeForm (towerOut P W p) (downOut P W p) (pull k θ).toLinearMap x) := by
  subst q; rfl

theorem alignOut_zero {p q : ℤ} (eq : p=q) (x : OutDegree P W p n)
    (h : x.val m = 0) : (alignOut P W n eq x).val m = 0 := by
  subst q; exact h

theorem alignOut_image {p q d e : ℤ} (eq : p=q) (ed : e=d) (x : OutDegree P W p n)
    (hx : x.val m ∈ LinearMap.range ((piece k n e).subtype.lTensor (towerOut P W p m))) :
    (alignOut P W n eq x).val m ∈
      LinearMap.range ((piece k n d).subtype.lTensor (towerOut P W q m)) := by
  subst q; subst d; exact hx

#print axioms profiles_complete
#print axioms profile_sum
#print axioms alignOut_pull
#print axioms alignOut_zero
#print axioms alignOut_image
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
