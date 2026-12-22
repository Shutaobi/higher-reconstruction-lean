import HigherReconstruction.DiagonalCentralSupport

/-!
# The cone step with the explicit sum of the two nilpotence exponents

The power killing Z forces the action on Y to factor through X; then the
power killing X annihilates it. This uses no exactness of homology and no
boundedness of any of the complexes.
-/
noncomputable section
namespace HigherReconstruction.GeneratorAction
open CategoryTheory
universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] {X Y Z : C}
namespace Triangles.Central
open CategoryTheory.Limits
variable {T : Triangles C} (c : T.Central)

theorem cone (i : X ⟶ Y) (p : Y ⟶ Z) (d : T.triangle i p)
    {n m : ℕ} (a : c.value X ^ n = 0) (b : c.value Z ^ m = 0) :
    c.value Y ^ (n+m) = 0 := by
  have kill : (c.value Y ^ m) ≫ p = 0 := by
    rw [← c.natural,b,comp_zero]
  obtain ⟨s,hs⟩ := T.exact d _ kill
  rw [pow_add,End.mul_def,← hs,Category.assoc,c.natural,a,zero_comp,comp_zero]

theorem summand (i : X ⟶ Y) (p : Y ⟶ X) (e : i ≫ p = 𝟙 X)
    {n : ℕ} (a : c.value Y ^ n = 0) : c.value X ^ n = 0 := by
  have q := congrArg (fun t => i ≫ t) (c.natural p n)
  simp only [a,zero_comp,comp_zero,← Category.assoc,e,Category.id_comp] at q
  exact q

theorem translate (m : ℤ) {n : ℕ} (a : c.value X ^ n = 0) :
    c.value ((T.shift m).obj X) ^ n = 0 := by
  letI := T.preserves m
  rw [c.shifted,a]
  exact (T.shift m).map_zero _ _

theorem thick {G : C} (h : IsNilpotent (c.value G)) (g : T.Thick G X) :
    IsNilpotent (c.value X) := by
  induction g with
  | base => exact h
  | translate _ m ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨n,c.translate m hn⟩
  | summand _ i p e ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨n,c.summand i p e hn⟩
  | extension _ _ i p d ih jh =>
    obtain ⟨n,hn⟩ := ih
    obtain ⟨m,hm⟩ := jh
    exact ⟨n+m,c.cone i p d hn hm⟩

theorem supported {G : C} (h : c.value G = 0) (g : T.Thick G X) :
    IsNilpotent (c.value X) := c.thick ⟨1,by rw [pow_one,h]⟩ g

#print axioms cone
#print axioms thick
#print axioms supported
end Triangles.Central
end HigherReconstruction.GeneratorAction
end
