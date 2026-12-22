import HigherReconstruction.DiagonalKunnethProjection

/-! # Tensoring maps on the algebraic direct-sum totalization -/
namespace HigherReconstruction.DiagonalTensor
noncomputable section
open DiagonalTower DiagonalWeights
open scoped TensorProduct Classical
universe u v
variable {k : Type u} [Field k] {n m t : ℤ}
    {C D E F : Cochain.{u,v} k}

def mapAt (f : ∀ n, C.X n →ₗ[k] E.X n) (g : ∀ n, D.X n →ₗ[k] F.X n) (n : ℤ) :
    space C D n →ₗ[k] space E F n :=
  lift C D (fun i => (pure E F i).compl₁₂ (f i.p) (g i.q))

theorem mapAt_pure (f : ∀ n, C.X n →ₗ[k] E.X n) (g : ∀ n, D.X n →ₗ[k] F.X n)
    (i : Place n) (x : C.X i.p) (y : D.X i.q) :
    mapAt (C:=C) (D:=D) (E:=E) (F:=F) f g n (pure C D i x y) = pure E F i (f i.p x) (g i.q y) :=
  lift_pure C D (fun j => (pure E F j).compl₁₂ (f j.p) (g j.q)) i x y

variable (f : Chain C E) (g : Chain D F)
def induced : Chain (total C D) (total E F) where
  app := mapAt (C:=C) (D:=D) (E:=E) (F:=F) f.app g.app
  comm n x := by
    induction x using induction_space C D with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy]
    | basic i x y =>
      change diff E F n (mapAt (C:=C) (D:=D) (E:=E) (F:=F) f.app g.app n (pure C D i x y)) =
        mapAt (C:=C) (D:=D) (E:=E) (F:=F) f.app g.app (n+1) (diff C D n (pure C D i x y))
      rw [mapAt_pure,diff_pure,diff_pure,map_add,twist_map,mapAt_pure,mapAt_pure,f.comm,g.comm]
      rfl

theorem induced_pure (i : Place n) (x : C.X i.p) (y : D.X i.q) :
    (induced f g).app n (pure C D i x y) = pure E F i (f.app i.p x) (g.app i.q y) :=
  mapAt_pure f.app g.app i x y

theorem induced_injective (hf : ∀ n, Function.Injective (f.app n))
    (hg : ∀ n, Function.Injective (g.app n)) (n : ℤ) : Function.Injective ((induced f g).app n) := by
  choose a ha using fun n => (f.app n).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (hf n))
  choose b hb using fun n => (g.app n).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (hg n))
  apply Function.LeftInverse.injective (g:=mapAt (C:=E) (D:=F) (E:=C) (F:=D) a b n)
  intro x
  induction x using induction_space C D with
  | zero => rw [map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | basic i x y =>
    rw [induced_pure,mapAt_pure,show a i.p (f.app i.p x) = x from LinearMap.congr_fun (ha _) _,
      show b i.q (g.app i.q y) = y from LinearMap.congr_fun (hb _) _]

#print axioms induced_pure
#print axioms induced_injective
end
end HigherReconstruction.DiagonalTensor
