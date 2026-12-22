import HigherReconstruction.PeifferNodeParity
import HigherReconstruction.PeifferNodeNormal
import HigherReconstruction.PeifferNodeIdeal

/-! # k[[s]][[v]][[u]][[w]] / (w²−uv) ≃ (k[[s]][[b]][[a]])^σ
This computes the whole fixed subalgebra, not just the relation on
three displayed elements. Both parities and the infinite-series
kernel of substitution are accounted for.
-/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
open PowerSeries
universe u
variable {k : Type u} [Field k]

open Division

theorem expand_add (x y c d : Triple k) :
    parityPair (x+c) (y+d) = parityPair x y + parityPair c d := by
  simp only [parityPair,map_add,mul_add]
  abel

theorem expand_mul (x y c d : Triple k) :
    parityPair (x*c+uv X*(y*d)) (x*d+y*c) = parityPair x y * parityPair c d := by
  simp only [parityPair,map_add,map_mul]
  rw [show squares k (uv X) = t k*t k from squares_product,
    add_mul,mul_add,mul_add,mul_add,mul_mul_mul_comm (t k) _ (t k),
    mul_left_comm (squares k x) (t k),mul_assoc (t k) _ (squares k c)]
  abel

abbrev Surface (k : Type u) [Field k] := Q (X:PowerSeries (O k))

variable [NeZero (2:k)]

def surfaceEquiv (k : Type u) [Field k] [NeZero (2:k)] : Surface k ≃ Fixed k :=
  (coords (X:PowerSeries (O k))).symm.trans (toFixed k)

theorem surfaceEquiv_normal (x y : Triple k) :
    (surfaceEquiv k (normal X (x,y))).val = parityPair x y := by
  change (toFixed k ((coords X).symm (coords X (x,y)))).val = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem surfaceEquiv_C (x : Triple k) : (surfaceEquiv k (π X (C x))).val = squares k x := by
  have e := surfaceEquiv_normal x 0
  rw [normal_apply,coord,coord,map_zero,map_zero,mul_zero,add_zero,
    parityPair,map_zero,mul_zero,add_zero] at e
  exact e

def hypersurface (k : Type u) [Field k] [NeZero (2:k)] :
    Surface k ≃ₐ[k] Fixed k where
  toEquiv := surfaceEquiv k
  map_add' := by
    intro a b
    obtain ⟨⟨x,y⟩,rfl⟩ := (normal_bijective X).2 a
    obtain ⟨⟨c,d⟩,rfl⟩ := (normal_bijective X).2 b
    apply Subtype.ext
    change (surfaceEquiv k (normal X (x,y)+normal X (c,d))).val =
      (surfaceEquiv k (normal X (x,y))).val+(surfaceEquiv k (normal X (c,d))).val
    rw [←normal_add,surfaceEquiv_normal,surfaceEquiv_normal,surfaceEquiv_normal,expand_add]
  map_mul' := by
    intro a b
    obtain ⟨⟨x,y⟩,rfl⟩ := (normal_bijective X).2 a
    obtain ⟨⟨c,d⟩,rfl⟩ := (normal_bijective X).2 b
    apply Subtype.ext
    change (surfaceEquiv k (normal X (x,y)*normal X (c,d))).val =
      (surfaceEquiv k (normal X (x,y))).val*(surfaceEquiv k (normal X (c,d))).val
    rw [←normal_mul,surfaceEquiv_normal,surfaceEquiv_normal,surfaceEquiv_normal,expand_mul]
  commutes' := by
    intro c
    apply Subtype.ext
    have g : π (X:PowerSeries (O k)) (algebraMap k (Division.P (PowerSeries (O k))) c) =
        algebraMap k (Surface k) c := (Ideal.Quotient.mkₐ k (equation (X:PowerSeries (O k)))).commutes c
    change (surfaceEquiv k (algebraMap k (Surface k) c)).val = algebraMap k (Triple k) c
    rw [←g,PowerSeries.algebraMap_apply (A:=Triple k),surfaceEquiv_C,AlgHom.commutes]

theorem on_u : hypersurface k (π X (C X)) = (reflection k).u :=
  Subtype.ext ((surfaceEquiv_C _).trans squares_X)

theorem on_v : hypersurface k (π X (C (C X))) = (reflection k).v :=
  Subtype.ext ((surfaceEquiv_C _).trans squares_CX)

theorem on_w : hypersurface k (π X X) = (reflection k).w := by
  apply Subtype.ext
  have h := surfaceEquiv_normal (0:Triple k) 1
  rw [normal_apply,coord,coord,map_zero,map_zero,map_one,map_one,mul_one,zero_add,
    parityPair,map_zero,map_one,mul_one,zero_add] at h
  exact h

def ruling (k : Type u) [Field k] : Ideal (Surface k) := Ideal.span {π X (C X),π X X}

theorem ruling_map :
    (ruling k).map (hypersurface k).toRingHom = (reflection k).I := by
  rw [ruling,Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
  change Ideal.span {hypersurface k (π X (C X)),hypersurface k (π X X)} = _
  rw [on_u,on_w]
  rfl

#print axioms ruling_map
#print axioms hypersurface
#print axioms on_u
#print axioms on_v
#print axioms on_w
end HigherReconstruction.ResidueDual.Node
