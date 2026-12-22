import HigherReconstruction.FPCut

/-!
# The five corner relations imply the single global relation, including its closure
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Edge Vanish
universe u v
variable {R : Type u} [CommRing R] {S : Type v} [Ring S] [Algebra R S]
  {b : Weyl.Vec R} {I : Ideal R}



variable (D : Diagram b S) (f : Paths R →ₐ[R] S)
    (fe : ∀ i, f (e i) = D.E i) (fa : ∀ a, f (arrow a) = D.X a)
include fe fa

theorem kill_defect : f (defect b) = 0 := by
  simp only [defect,μ,term,diag,map_smul,map_sub,map_add,map_mul,fe,fa]
  change D.X u₁ * D.X v₁ - D.X v₁ * D.X u₁ +
      (D.X u₂ * D.X v₂ - D.X v₂ * D.X u₂) +
      (D.X Edge.plus * D.X qplus - D.X qplus * D.X Edge.plus) +
      (D.X Edge.minus * D.X qminus - D.X qminus * D.X Edge.minus) -
      ((b 0-b 1) • D.E 0 + (b 1-b 2) • D.E 1 + (b 2-b 3) • D.E 2 +
       (b 3-b 4) • D.E 3 + (b 3+b 4) • D.E 4) = 0
  rw [←D.first,←D.second,←D.fork,D.pos,D.neg,neg_smul,neg_smul]
  abel

theorem kill_rel {x : Paths R} (hx : x ∈ rel b) : f x = 0 := by
  rw [rel,TwoSidedIdeal.mem_asIdeal] at hx
  refine TwoSidedIdeal.span_induction (p:=fun z _ => f z = 0)
    ?_ (map_zero f) ?_ ?_ ?_ ?_ hx
  · intro y hy
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact kill_defect D f fe fa
  · intro x y _ _ hx hy;rw [map_add,hx,hy,add_zero]
  · intro x _ hx;rw [map_neg,hx,neg_zero]
  · intro a x _ hx;rw [map_mul,hx,mul_zero]
  · intro a x _ hx;rw [map_mul,hx,zero_mul]

theorem kill_closed (hb : ∀ i, b i ∈ I) {n : ℕ} (hz : ∀ r ∈ I^n, algebraMap R S r = 0)
    (x : Paths R) (hx : x ∈ closed I b) : f x = 0 := by
  obtain ⟨y,hy,he⟩ := (mem_closed _ _ _).mp hx (13*n)
  have q := kill_level D f fa hz hb he
  rw [map_sub,kill_rel D f fe fa hy,sub_zero] at q
  exact q

#print axioms kill_closed
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

