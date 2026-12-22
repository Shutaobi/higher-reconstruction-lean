import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace
import HigherReconstruction.HHBarGenerators

/-!
# §4: test dg modules and lifting cycles over the ground field

These hypotheses are only the ordinary graded dg right module axioms
actually needed in the K-projectivity argument. No resolution, derived
comparison, projectivity, or choice of a contracting Q-linear operator is
included. In particular, acyclicity is a separate pointwise hypothesis.
-/

namespace HigherReconstruction.HHBarMap
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
open scoped TensorProduct

variable {k A R Q S T : Type*} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  {M : Model k A R} (P : DGSide M Q) (U : RightAct k R S)



structure Target (P : DGSide M Q) (T : Type*) [AddCommGroup T] [Module k T] where
  action : RightAct k Q T
  δ : T →ₗ[k] T
  weight : ℤ → Submodule k T
  square : ∀ x, δ (δ x) = 0
  δ_grade : ∀ i x, x ∈ weight i → δ x ∈ weight (i+1)
  act_grade : ∀ i x, x ∈ weight i → ∀ a, action.act (P.unsuspend (Finsupp.single a 1)) x ∈
      weight (i+(M.g a+1))
  leibniz : ∀ i x, x ∈ weight i → ∀ q, δ (action.act q x) =
    action.act q (δ x) + koszulSign k i • action.act (P.dQ q) x

namespace Target

variable {P} (V : Target P T)

def Acyclic : Prop :=
  ∀ i x, x ∈ V.weight i → V.δ x = 0 → ∃ y ∈ V.weight (i-1), V.δ y = x

def Hom (p : ℤ) (F : NormalTerm M S Q →ₗ[k] T) : Prop :=
  (∀ z q, F (normalAct M q z) = V.action.act q (F z)) ∧
  ∀ i z, z ∈ normalWeight P S i → F z ∈ V.weight (i+p)

/-- A k-linear section on each homogeneous cycle space, extended off that
space. Only its indicated restriction is used for solving the equation. -/
theorem splitting (acyclic : V.Acyclic) (j : ℤ) :
    ∃ t : T →ₗ[k] T, (∀ x, t x ∈ V.weight (j-1)) ∧
      ∀ x ∈ V.weight j, V.δ x = 0 → V.δ (t x) = x := by
  let D := V.δ.comp (V.weight (j-1)).subtype
  have surj : Function.Surjective D.rangeRestrict := by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  obtain ⟨s,hs⟩ := D.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr surj)
  obtain ⟨t,ht⟩ := s.exists_extend
  refine ⟨(V.weight (j-1)).subtype.comp t, fun x => (t x).property, ?_⟩
  intro x hx hd
  obtain ⟨y,hy,he⟩ := acyclic j x hx hd
  let z : LinearMap.range D := ⟨x,⟨⟨y,hy⟩,he⟩⟩
  have htz : t x = s z := LinearMap.congr_fun ht z
  have hsz : D (s z) = x := congrArg Subtype.val (LinearMap.congr_fun hs z)
  change D (t x) = x
  rwa [htz]

noncomputable def split (acyclic : V.Acyclic) (j : ℤ) : T →ₗ[k] T :=
  Classical.choose (V.splitting acyclic j)

theorem split_grade (acyclic : V.Acyclic) (j : ℤ) (x : T) :
    V.split acyclic j x ∈ V.weight (j-1) :=
  (Classical.choose_spec (V.splitting acyclic j)).1 x

theorem split_cycle (acyclic : V.Acyclic) (j : ℤ) (x : T)
    (hx : x ∈ V.weight j) (hd : V.δ x = 0) : V.δ (V.split acyclic j x) = x :=
  (Classical.choose_spec (V.splitting acyclic j)).2 x hx hd

open Normal

theorem hom_of_freeGen {p : ℤ} {F : NormalTerm M S Q →ₗ[k] T}
    (right : ∀ z q, F (normalAct M q z) = V.action.act q (F z))
    (grade : ∀ (s : S) w, F (freeGen M w s) ∈ V.weight (degree M.g w+p)) : V.Hom p F := by
  refine ⟨right,?_⟩
  intro n z hz
  obtain ⟨x,hx,rfl⟩ := hz
  have h : chainWeight P S n ≤ (V.weight (n+p)).comap (F.comp (degenerate M S Q).mkQ) := by
    apply Submodule.span_le.mpr
    rintro y ⟨s,w,a,ha,rfl⟩
    change F (tensor M s w (P.unsuspend (Finsupp.single a 1))) ∈ V.weight (n+p)
    rw [← act_freeGen,right, show n+p = degree M.g w+p+(M.g a+1) by omega]
    exact V.act_grade _ _ (grade s w) a
  exact h hx

#print axioms splitting
#print axioms hom_of_freeGen
end Target
end HigherReconstruction.HHBarMap

