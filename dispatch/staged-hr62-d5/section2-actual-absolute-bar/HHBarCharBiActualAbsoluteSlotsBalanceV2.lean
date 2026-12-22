import HigherReconstruction.DiagonalBiactionModule
import HigherReconstruction.DiagonalEnrichedHom

/-! In the original absolute enveloping algebra, the first factor acts on
the right and the opposite factor acts on the left. A graded family on
arbitrary modules for this exact algebra is balanced as soon as it
commutes with these two literal actions. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open DiagonalDGA DiagonalRight DiagonalTower DiagonalTensor DiagonalOrdinary
  DiagonalWeights DiagonalEnriched FormalDiagonalHessian

universe u v
variable {k : Type u} [Field k] {I : Type v} [Fintype I]
variable {A : DiagonalDGA.Algebra.{u,max u v} k}

def actualAbsoluteRightSlot {r : ℤ} (x : A.c.X r) : (total A.c A.c).X r :=
  DiagonalTensor.pure A.c A.c ⟨r,0,add_zero r⟩ x A.u

def actualAbsoluteLeftSlot {r : ℤ} (y : A.c.X r) : (total A.c A.c).X r :=
  DiagonalTensor.pure A.c A.c ⟨0,r,zero_add r⟩ A.u y

private theorem actualAbsolutePure_reindex {m : ℤ} (i j : Place m)
    (hp : i.p=j.p) (hq : i.q=j.q)
    {x : A.c.X i.p} {y : A.c.X i.q} {x' : A.c.X j.p} {y' : A.c.X j.q}
    (hx : (hp ▸ x) = x') (hy : (hq ▸ y) = y') :
    DiagonalTensor.pure A.c A.c i x y = DiagonalTensor.pure A.c A.c j x' y' := by
  cases i with
  | mk p q e =>
    cases j with
    | mk p' q' e' =>
      change p=p' at hp
      change q=q' at hq
      subst p'
      subst q'
      have hx' : x=x' := hx
      have hy' : y=y' := hy
      cases hx'
      cases hy'
      rfl

private theorem actualAbsoluteMul_reindex {p q r : ℤ} (e : p+q=r)
    (x : A.c.X p) (y : A.c.X q) :
    (e ▸ A.m rfl x y : A.c.X r) = A.m e x y := by
  cases e
  rfl

variable {b : I → P k I} (α : Morphism (RingHom.id k) A (ordinaryAlgebra b))
  (hi : ∀ n, Function.Injective (α.f.app n))

theorem actualAbsolutePure_eq_slots {r : ℤ} (i : Place r)
    (x : A.c.X i.p) (y : A.c.X i.q) :
    (enveloped α hi).m i.sum (actualAbsoluteRightSlot x) (actualAbsoluteLeftSlot y) =
      DiagonalTensor.pure A.c A.c i x y := by
  let j : Place i.p := ⟨i.p,0,add_zero i.p⟩
  let l : Place i.q := ⟨0,i.q,zero_add i.q⟩
  change (enveloped α hi).m i.sum (DiagonalTensor.pure A.c A.c j x A.u)
    (DiagonalTensor.pure A.c A.c l A.u y) = _
  rw [enveloped_mul α hi,show j.q*i.q=0 from zero_mul i.q]
  rw [show ∀ z : (total A.c A.c).X r, twist (0:ℤ) z = z from fun _ => if_pos rfl]
  exact actualAbsolutePure_reindex _ i (add_zero i.p) (add_zero i.q)
    ((actualAbsoluteMul_reindex (add_zero i.p) x A.u).trans (A.unit x).2)
    ((actualAbsoluteMul_reindex (add_zero i.q) y A.u).trans (A.unit y).2)

variable {M N : ModuleR (enveloped α hi).source} {p : ℤ} (f : Family M N p)

theorem actualAbsolute_slots_respects
    (hRight : ∀ {q r s t m : ℤ} (a : q+r=s) (b : p+q=t) (c : p+s=m) (e : t+r=m)
      (x : A.c.X r) (v : (M.c ()).X q),
      f () s m ⟨c⟩ (M.act (X:=()) (Y:=()) q r s a (actualAbsoluteRightSlot x) v) =
        N.act (X:=()) (Y:=()) t r m e (actualAbsoluteRightSlot x) (f () q t ⟨b⟩ v))
    (hLeft : ∀ {q r s t m : ℤ} (a : q+r=s) (b : p+q=t) (c : p+s=m) (e : t+r=m)
      (y : A.c.X r) (v : (M.c ()).X q),
      f () s m ⟨c⟩ (M.act (X:=()) (Y:=()) q r s a (actualAbsoluteLeftSlot y) v) =
        N.act (X:=()) (Y:=()) t r m e (actualAbsoluteLeftSlot y) (f () q t ⟨b⟩ v)) :
    Respects f := by
  intro X Y q r s t m a b c e g v
  cases X
  cases Y
  induction g using induction_space A.c A.c with
  | zero => simp only [map_zero,LinearMap.zero_apply]
  | add x y hx hy => simp only [map_add,LinearMap.add_apply,hx,hy]
  | basic i x y =>
    rcases i with ⟨l,j,h⟩
    subst r
    have hS : q+l+j=s := by omega
    have hM : t+l+j=m := by omega
    have hT : p+(q+l)=t+l := by omega
    have prod := actualAbsolutePure_eq_slots α hi (⟨l,j,rfl⟩ : Place (l+j)) x y
    have hfM : M.act (X:=()) (Y:=()) (q+l) j s hS (actualAbsoluteLeftSlot y)
        (M.act (X:=()) (Y:=()) q l (q+l) rfl (actualAbsoluteRightSlot x) v) =
        M.act (X:=()) (Y:=()) q (l+j) s a
          ((enveloped α hi).m rfl (actualAbsoluteRightSlot x) (actualAbsoluteLeftSlot y)) v :=
      act_assoc (X:=()) (Y:=()) (Z:=()) M rfl hS a v
        (actualAbsoluteRightSlot x) (actualAbsoluteLeftSlot y)
    have hfN : N.act (X:=()) (Y:=()) (t+l) j m hM (actualAbsoluteLeftSlot y)
        (N.act (X:=()) (Y:=()) t l (t+l) rfl (actualAbsoluteRightSlot x) (f () q t ⟨b⟩ v)) =
        N.act (X:=()) (Y:=()) t (l+j) m e
          ((enveloped α hi).m rfl (actualAbsoluteRightSlot x) (actualAbsoluteLeftSlot y))
          (f () q t ⟨b⟩ v) :=
      act_assoc (X:=()) (Y:=()) (Z:=()) N rfl hM e (f () q t ⟨b⟩ v)
        (actualAbsoluteRightSlot x) (actualAbsoluteLeftSlot y)
    rw [prod] at hfM hfN
    rw [← hfM,← hfN,hLeft hS hT c hM,hRight rfl b hT rfl]

#print axioms actualAbsolutePure_eq_slots
#print axioms actualAbsolute_slots_respects
end HigherReconstruction.Characteristic.DiagonalBar
