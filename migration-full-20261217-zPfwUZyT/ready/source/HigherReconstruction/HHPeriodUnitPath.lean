import HigherReconstruction.HHPeriodProduct

/-!
# Transporting a period across a zigzag

Forward steps use actual dg maps, backward steps lift both factors
on cohomology and reflect their two product identities in degree zero.
No distinguished period is required on intermediate models.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z

open HHPrimitive.COS HHBarMap.DGSide BarCoderivation
variable {k : Type u} [Field k] {A B T : AlgebraDG k}
  {i j l : ℤ}

namespace PeriodUnit

def push (f : StrictDG A.W A.d B.W B.d) (a : PeriodUnit A i) : PeriodUnit B i where
  x := f.cycles i a.x
  y := f.cycles (-i) a.y
  xy := by
    obtain ⟨z,hz,e⟩ := a.xy
    refine ⟨f.alg z,f.grade hz,?_⟩
    rw [← f.chain,e,map_sub,map_mul,map_one]
    rfl
  yx := by
    obtain ⟨z,hz,e⟩ := a.yx
    refine ⟨f.alg z,f.grade hz,?_⟩
    rw [← f.chain,e,map_sub,map_mul,map_one]
    rfl

theorem lift (f : Edge A B) (x : Cy B i) :
    ∃ y : Cy A i, cls B i (f.f.cycles i y) = cls B i x := by
  obtain ⟨v,h⟩ := (f.qi i).surjective (cls B i x)
  obtain ⟨y,rfl⟩ := (At.boundaries A.W A.d i).mkQ_surjective v
  exact ⟨y,h⟩

theorem reflect (f : Edge A B) {x : Cy A i} {y : Cy A j} {x' : Cy B i} {y' : Cy B j}
    (e : i+j=0) (px : cls B i (f.f.cycles i x) = cls B i x')
    (py : cls B j (f.f.cycles j y) = cls B j y')
    (p : ∃ z ∈ B.W (-1), B.d z = x'.val*y'.val - 1) :
    ∃ z ∈ A.W (-1), A.d z = x.val*y.val - 1 := by
  apply (cls_eq (product x y e) (unitCy A)).mp
  apply (f.qi 0).injective
  rw [product_map (A:=A) (B:=B),one_map (A:=A) (B:=B),product_congr e px py]
  exact product_one _ _ e p

theorem pull (f : Edge A B) (b : PeriodUnit B i) : Nonempty (PeriodUnit A i) := by
  obtain ⟨x,hx⟩ := lift f b.x
  obtain ⟨y,hy⟩ := lift f b.y
  exact ⟨⟨x,y,reflect f (by omega) hx hy b.xy,reflect f (by omega) hy hx b.yx⟩⟩

theorem along (p : Zigzag A B) (a : PeriodUnit A i) : Nonempty (PeriodUnit B i) := by
  induction p with
  | nil => exact ⟨a⟩
  | fwd p f h =>
    obtain ⟨b⟩ := h
    exact ⟨push (B:=_) f.f b⟩
  | bwd p f h =>
    obtain ⟨b⟩ := h
    exact pull f b

end PeriodUnit

end HigherReconstruction.Periodic
