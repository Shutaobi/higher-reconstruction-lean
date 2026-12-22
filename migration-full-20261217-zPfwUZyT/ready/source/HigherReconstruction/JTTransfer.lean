import HigherReconstruction.CompletedBarAugmentedCone
import HigherReconstruction.CompletedFiltration

/-!
# Transfer between two genuine gradings of the ordinary comparison cone

The convention on the acyclic N-indexed cone is (-d a, f a + d b);
the Z-graded cone calculation uses (a,b) with d b = f a. An explicit
minus on the source converts one to the other.
-/
noncomputable section
namespace HigherReconstruction.PCDual.Joint
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.CompletedBarAugmentedCone
open HigherReconstruction.CompletedBarFlatComplex
universe u
variable {k V W : Type u} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {G : Grading k V} {H : Grading k W}
    {A B : ℕ → Type u}
    [∀ i, AddCommGroup (A i)] [∀ i, Module k (A i)]
    [∀ i, AddCommGroup (B i)] [∀ i, Module k (B i)]
    {d : ∀ n, A (n+1) →ₗ[k] A n} {d' : ∀ n, B (n+1) →ₗ[k] B n}


structure Index (G : Grading k V) (d : ∀ n, A (n+1) →ₗ[k] A n) where
  e : ∀ n, A n →ₗ[k] V
  inj : ∀ n, Function.Injective (e n)
  grade : ∀ n : ℕ, ∀ x, e n x ∈ G.C (-(n:ℤ))
  top : ∀ n, 0 < n → ∀ x ∈ G.C n, x=0
  onto : ∀ n : ℕ, ∀ x ∈ G.C (-(n:ℤ)), ∃ z, e n z=x
  diff : ∀ n z, e n (d n z) = G.d (e (n+1) z)

namespace Index
variable (L : Index G d) (T : Index H d') (p : ChainMap A B d d') (F : Chain G H)
    (sq : ∀ n x, F.f (L.e n x)=T.e n (p.f n x))

theorem top_d (x : A 0) : G.d (L.e 0 x)=0 :=
  L.top 1 (by decide) _ (G.shift (L.grade 0 x))

include sq in
theorem step (ac : Acyclic (Cone A B) (coneD p)) (n : ℕ) (x : A n) (y : B (n+1))
    (hx : G.d (L.e n x)=0) (hy : H.d (T.e (n+1) y) = F.f (L.e n x)) :
    ∃ u : A (n+1), ∃ v : B (n+2), x = d n u ∧ y = p.f (n+1) u + d' (n+1) v := by
  have cy : p.f n (-x) + d' n y = 0 := by
    apply T.inj n
    rw [map_add,map_neg,map_neg,T.diff,hy,sq,neg_add_cancel,map_zero]
  have hc : coneD p n (-x,y)=0 := by
    cases n with
    | zero => exact cy
    | succ i =>
      rw [coneD_succ,cy]
      have hd : d i x=0 := (L.inj i) (by rw [L.diff,hx,map_zero])
      rw [map_neg,hd,neg_zero,neg_zero];rfl
  obtain ⟨⟨u,v⟩,he⟩ := (ac.step n (-x,y)).mp hc
  rw [coneD_succ] at he
  have he' := Prod.mk.inj he
  exact ⟨u,v,(neg_inj.mp he'.1).symm,he'.2.symm⟩

include sq in
theorem transfer (ac : Acyclic (Cone A B) (coneD p)) : QuasiIso F := by
  apply ConeExact.quasiIso
  intro i a b ha hb hda hdb
  rcases lt_trichotomy i 0 with hi|hi|hi
  · obtain ⟨n,rfl⟩ : ∃ n : ℕ, i= -((n+1:ℕ):ℤ) := ⟨(-i-1).toNat,by omega⟩
    rw [show -((n+1:ℕ):ℤ)+1= -(n:ℤ) from by omega] at ha
    obtain ⟨x,rfl⟩ := L.onto n _ ha
    obtain ⟨y,rfl⟩ := T.onto (n+1) _ hb
    obtain ⟨u,v,hu,hv⟩ := L.step T p F sq ac n x y hda hdb
    refine ⟨L.e _ u,T.e _ v,L.grade _ _,?_,?_,?_⟩
    · rw [show -((n+1:ℕ):ℤ)-1= -((n+2:ℕ):ℤ) from by omega]
      exact T.grade _ _
    · rw [hu,L.diff]
    · rw [hv,map_add,T.diff,sq]
  · subst i
    obtain ⟨y,rfl⟩ := T.onto 0 b hb
    obtain ⟨⟨u,v⟩,h⟩ := ac.top y
    rw [coneD_zero] at h
    refine ⟨L.e _ u,T.e _ v,L.grade 0 _,T.grade 1 _,?_,?_⟩
    · rw [L.top 1 (by decide) _ ha,L.top_d]
    · rw [← h,map_add,T.diff,sq]
  · refine ⟨0,0,(G.C _).zero_mem,(H.C _).zero_mem,?_,?_⟩
    · rw [L.top (i+1) (by omega) a ha,map_zero]
    · rw [T.top i hi b hb,map_zero,map_zero,add_zero]

#print axioms step
#print axioms transfer
end Index
end HigherReconstruction.PCDual.Joint
