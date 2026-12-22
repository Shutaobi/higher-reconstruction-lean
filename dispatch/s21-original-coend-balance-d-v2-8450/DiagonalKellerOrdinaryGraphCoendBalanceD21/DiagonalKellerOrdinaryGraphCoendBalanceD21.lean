import HigherReconstruction.DiagonalKellerOrdinaryGraphCoendBalance21
import Mathlib.Tactic.Abel

/-! The ordinary tensor differential on the literal one-edge coend.
The derivative of a given balancing vector is the exact signed sum of
three balancing vectors in the original finite-support direct sum. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph.OrdinaryCoend
open DiagonalRight DiagonalTower DiagonalWeights
open scoped Classical DirectSum TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}
  (F : L.Embedding M) (K : S) (b : T)

local notation "D" => rightRepresentable L K
local notation "P" => ordinaryGraphCoendPure21 F K b
local notation "ρ" => ordinaryGraphCoendBalanceVector21 F K b

private def bareDCell21 (a : S) {p q n : ℤ} (h : p+q=n) :
    (((D).c a).X p ⊗[k] (edge F (Sum.inr b) (Sum.inl a)).X q) →ₗ[k]
      OrdinaryGraphCoendBare21 F K b (n+1) :=
  let ℓ := (DirectSum.lof k (OrdinaryGraphCoendIndex21 S (n+1))
    (OrdinaryGraphCoendCell21 F K b (n+1)) (a,⟨(p+1,q),by omega⟩)).comp
      (TensorProduct.map (((D).c a).d p) LinearMap.id)
  let r := (DirectSum.lof k (OrdinaryGraphCoendIndex21 S (n+1))
    (OrdinaryGraphCoendCell21 F K b (n+1)) (a,⟨(p,q+1),by omega⟩)).comp
      (TensorProduct.map LinearMap.id ((edge F (Sum.inr b) (Sum.inl a)).d q))
  ℓ + (if p % 2 = 0 then r else -r)

def ordinaryGraphCoendBareD21 (n : ℤ) :
    OrdinaryGraphCoendBare21 F K b n →ₗ[k] OrdinaryGraphCoendBare21 F K b (n+1) :=
  DirectSum.toModule k (OrdinaryGraphCoendIndex21 S n)
    (OrdinaryGraphCoendBare21 F K b (n+1))
    (fun i => bareDCell21 F K b i.1 i.2.property)

theorem ordinaryGraphCoendBareD_pure21 (a : S) {p q n : ℤ} (h : p+q=n)
    (f : ((D).c a).X p) (z : (edge F (Sum.inr b) (Sum.inl a)).X q) :
    ordinaryGraphCoendBareD21 F K b n (P a h f z) =
      P a (show p+1+q=n+1 by omega) (((D).c a).d p f) z +
      twist p (P a (show p+(q+1)=n+1 by omega) f
        ((edge F (Sum.inr b) (Sum.inl a)).d q z)) := by
  simp only [ordinaryGraphCoendBareD21,ordinaryGraphCoendPure21,DirectSum.toModule_lof]
  by_cases e : p % 2 = 0 <;> simp [bareDCell21,twist,e]

private theorem pure_add_left21 (a : S) {p q n : ℤ} (h : p+q=n)
    (x y : ((D).c a).X p) (z : (edge F (Sum.inr b) (Sum.inl a)).X q) :
    P a h (x+y) z = P a h x z + P a h y z := by
  simp only [ordinaryGraphCoendPure21,TensorProduct.add_tmul,map_add]

private theorem pure_add_right21 (a : S) {p q n : ℤ} (h : p+q=n)
    (x : ((D).c a).X p) (y z : (edge F (Sum.inr b) (Sum.inl a)).X q) :
    P a h x (y+z) = P a h x y + P a h x z := by
  simp only [ordinaryGraphCoendPure21,TensorProduct.tmul_add,map_add]

private theorem pure_twist_left21 (a : S) {p q n : ℤ} (h : p+q=n) (m : ℤ)
    (x : ((D).c a).X p) (z : (edge F (Sum.inr b) (Sum.inl a)).X q) :
    P a h (twist m x) z = twist m (P a h x z) := by
  by_cases e : m % 2 = 0
  · simp only [twist,if_pos e]
  · simp only [twist,if_neg e,ordinaryGraphCoendPure21,TensorProduct.neg_tmul,map_neg]

private theorem pure_twist_right21 (a : S) {p q n : ℤ} (h : p+q=n) (m : ℤ)
    (x : ((D).c a).X p) (z : (edge F (Sum.inr b) (Sum.inl a)).X q) :
    P a h x (twist m z) = twist m (P a h x z) := by
  by_cases e : m % 2 = 0
  · simp only [twist,if_pos e]
  · simp only [twist,if_neg e,ordinaryGraphCoendPure21,TensorProduct.tmul_neg,map_neg]

/-- Only the output degree witness changes in this direct-sum coordinate. -/
private theorem pure_act_target21 {a a' : S} {p s q j n : ℤ}
    (e : p+s=j) (h : j+q=n)
    (f : ((D).c a).X p) (u : (L.hom a' a).X s)
    (z : (edge F (Sum.inr b) (Sum.inl a')).X q) :
    P a' h ((D).act (X:=a') (Y:=a) p s j e u f) z =
      P a' ((congrArg (fun i : ℤ => i+q) e).trans h)
        ((D).act (X:=a') (Y:=a) p s (p+s) rfl u f) z := by
  subst j
  rfl

private theorem pure_times_target21 {a a' : S} {p s q j n : ℤ}
    (e : s+q=j) (h : p+j=n)
    (f : ((D).c a).X p) (u : (L.hom a' a).X s)
    (z : (edge F (Sum.inr b) (Sum.inl a')).X q) :
    P a h f (times F (A:=Sum.inr b) (B:=Sum.inl a') (C:=Sum.inl a) e u z) =
      P a ((congrArg (fun i : ℤ => p+i) e).trans h) f
        (times F (A:=Sum.inr b) (B:=Sum.inl a') (C:=Sum.inl a) rfl u z) := by
  subst j
  rfl

private theorem pure_actD21 {a a' : S} {p s q n : ℤ} (h : (p+s+1)+q=n)
    (f : ((D).c a).X p) (u : (L.hom a' a).X s)
    (z : (edge F (Sum.inr b) (Sum.inl a')).X q) :
    P a' h (((D).c a').d (p+s) ((D).act (X:=a') (Y:=a) p s (p+s) rfl u f)) z =
      P a' (show (p+1)+s+q=n by omega)
        ((D).act (X:=a') (Y:=a) (p+1) s ((p+1)+s) rfl u (((D).c a).d p f)) z +
      twist p (P a' (show p+(s+1)+q=n by omega)
        ((D).act (X:=a') (Y:=a) p (s+1) (p+(s+1)) rfl ((L.hom a' a).d s u) f) z) := by
  rw [(D).leibniz (X:=a') (Y:=a) p s f u,pure_add_left21,pure_twist_left21]
  exact congrArg₂ (fun x y : OrdinaryGraphCoendBare21 F K b n => x+y)
    (pure_act_target21 F K b (show (p+1)+s=p+s+1 by omega) h (((D).c a).d p f) u z)
    (congrArg (twist p)
      (pure_act_target21 F K b (show p+(s+1)=p+s+1 by omega) h f ((L.hom a' a).d s u) z))

private theorem pure_timesD21 {a a' : S} {p s q n : ℤ} (h : p+(s+q+1)=n)
    (f : ((D).c a).X p) (u : (L.hom a' a).X s)
    (z : (edge F (Sum.inr b) (Sum.inl a')).X q) :
    P a h f ((edge F (Sum.inr b) (Sum.inl a)).d (s+q)
      (times F (A:=Sum.inr b) (B:=Sum.inl a') (C:=Sum.inl a) rfl u z)) =
      P a (show p+((s+1)+q)=n by omega) f
        (times F (A:=Sum.inr b) (B:=Sum.inl a') (C:=Sum.inl a) rfl ((L.hom a' a).d s u) z) +
      twist s (P a (show p+(s+(q+1))=n by omega) f
        (times F (A:=Sum.inr b) (B:=Sum.inl a') (C:=Sum.inl a) rfl u
          ((edge F (Sum.inr b) (Sum.inl a')).d q z))) := by
  rw [Table.Graph.differential F (A:=Sum.inr b) (B:=Sum.inl a') (C:=Sum.inl a)
    (rfl : s+q=s+q) u z,pure_add_right21,pure_twist_right21]
  exact congrArg₂ (fun x y : OrdinaryGraphCoendBare21 F K b n => x+y)
    (pure_times_target21 F K b (show (s+1)+q=s+q+1 by omega) h f ((L.hom a' a).d s u) z)
    (congrArg (twist s)
      (pure_times_target21 F K b (show s+(q+1)=s+q+1 by omega) h f u
        ((edge F (Sum.inr b) (Sum.inl a')).d q z)))

private theorem coend_twist_add21 {A : Type*} [AddCommGroup A] (p : ℤ) (x y : A) :
    twist p (x+y) = twist p x + twist p y := by
  unfold twist
  split <;> simp
  exact add_comm (-y) (-x)

private theorem coend_twist_sub21 {A : Type*} [AddCommGroup A] (p : ℤ) (x y : A) :
    twist p (x-y) = twist p x - twist p y := by
  by_cases e : p % 2 = 0
  · simp only [twist,if_pos e]
  · simp only [twist,if_neg e]
    abel

private theorem coend_twist_add_index21 {A : Type*} [AddCommGroup A] (p q : ℤ) (x : A) :
    twist p (twist q x) = twist (p+q) x := by
  unfold twist
  split <;> split <;> split <;> first | omega | rw [neg_neg] | rfl

theorem ordinaryGraphCoendBareD_balance21 {a a' : S} {p s q n : ℤ} (h : p+s+q=n)
    (f : ((D).c a).X p) (u : (L.hom a' a).X s)
    (z : (edge F (Sum.inr b) (Sum.inl a')).X q) :
    ordinaryGraphCoendBareD21 F K b n (ρ h f u z) =
      ρ (show (p+1)+s+q=n+1 by omega) (((D).c a).d p f) u z +
      twist p (ρ (show p+(s+1)+q=n+1 by omega) f ((L.hom a' a).d s u) z) +
      twist (p+s) (ρ (show p+s+(q+1)=n+1 by omega) f u
        ((edge F (Sum.inr b) (Sum.inl a')).d q z)) := by
  simp only [ordinaryGraphCoendBalanceVector21,map_sub,ordinaryGraphCoendBareD_pure21]
  rw [pure_actD21,pure_timesD21,coend_twist_add21,coend_twist_add_index21,
    coend_twist_sub21,coend_twist_sub21]
  abel

#print axioms ordinaryGraphCoendBareD21
#print axioms ordinaryGraphCoendBareD_pure21
#print axioms ordinaryGraphCoendBareD_balance21
end HigherReconstruction.PointRecovery.Morita.Table.Graph.OrdinaryCoend
end
