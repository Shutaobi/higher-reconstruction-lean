import HigherReconstruction.FXFree

/-!
# Universal property of the explicit deformed D₅ polynomial algebra
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Polynomial
open Edge
universe u
variable {R : Type u} [CommRing R] {b : Weyl.Vec R}


variable {B : Type u} [Ring B] [Algebra R B] (D : Diagram b B)

def lift : Raw R →ₐ[R] B := FreeAlgebra.lift R (Sum.elim D.E D.X)

theorem lift_e (i : V) : lift D (E i) = D.E i :=
  FreeAlgebra.lift_ι_apply (R:=R) (Sum.elim D.E D.X) (Sum.inl i)

theorem lift_a (a : Edge) : lift D (X a) = D.X a :=
  FreeAlgebra.lift_ι_apply (R:=R) (Sum.elim D.E D.X) (Sum.inr a)

theorem evaluate_rule (h : Full D) {x y : Raw R} (r : Rule b x y) : lift D x = lift D y := by
  cases r <;> simp only [map_mul,map_add,map_sub,map_smul,map_one,map_zero,apply_ite (lift D),
    lift_e,lift_a]
  · exact h
  · apply D.ortho
  · apply D.source
  · apply D.target
  · exact D.first
  · exact D.second
  · exact D.fork
  · exact D.pos
  · exact D.neg

theorem kill (h : Full D) (x : Raw R) (hx : x ∈ relations b) : lift D x = 0 := by
  rw [relations,TwoSidedIdeal.mem_asIdeal] at hx
  refine TwoSidedIdeal.span_induction (p:=fun z _ => lift D z = 0)
    ?_ (map_zero _) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨a,d,r,rfl⟩
    rw [map_sub,evaluate_rule D h r,sub_self]
  · intro x y _ _ hx hy;rw [map_add,hx,hy,add_zero]
  · intro x _ hx;rw [map_neg,hx,neg_zero]
  · intro a x _ hx;rw [map_mul,hx,mul_zero]
  · intro a x _ hx;rw [map_mul,hx,zero_mul]

def descend (h : Full D) : RingAt b →ₐ[R] B :=
  Ideal.Quotient.liftₐ _ (lift D) (kill D h)

theorem presented (b : Weyl.Vec R) : Presented (generators b) where
  one := full b
  property H h := by
    refine ⟨descend H h, ⟨lift_e H,lift_a H⟩,?_⟩
    rintro f ⟨he,ha⟩
    have hcomp : f.comp (q b) = lift H := by
      apply FreeAlgebra.hom_ext
      funext i
      cases i with
      | inl j => exact (he j).trans (lift_e H j).symm
      | inr a => exact (ha a).trans (lift_a H a).symm
    apply AlgHom.ext
    intro t
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective t
    exact DFunLike.congr_fun hcomp x

#print axioms presented
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Polynomial

