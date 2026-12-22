import HigherReconstruction.DiagonalTowerComplex

/-!
# A degree-indexed coordinate criterion for a chain map to be a quasi-isomorphism

Checking images on pure classes suffices if these span the source and
the target coordinate maps give a finite support and detect exactness.
There is no assumption of independence or exactness of the comparison.
-/
namespace HigherReconstruction.DiagonalTensor
noncomputable section
open DiagonalTower
open scoped Classical
universe u v
variable {k : Type u} [Field k] {C D : Cochain.{u,v} k}
variable {J : ℤ → Type}

def forget {R : Type*} [CommRing R] (φ : k →+* R) (M : Cochain.{_,v} R) :
    Cochain.{u,v} k := by
  letI (n : ℤ) : Module k (M.X n) := Module.compHom _ φ
  exact { X := M.X
          d n := {
            toFun := M.d n
            map_add' := (M.d n).map_add
            map_smul' a x := map_smul (M.d n) (φ a) x}
          dd := M.dd }

structure Data (D : Cochain.{u,v} k) (J : ℤ → Type) where
  ev : ∀ n, J n → D.X n →ₗ[k] k
  finite : ∀ n (x : D.X n), ∃ s : Finset (J n), ∀ i, i ∉ s → ev n i x = 0
  annihilate : ∀ n x i, ev (n+1) i (D.d n x) = 0
  exactAt : ∀ n x, D.d (n+1) x = 0 → (∀ i, ev (n+1) i x = 0) → ∃ y, D.d n y = x

structure ListOf (D : Cochain.{u,v} k) (J : ℤ → Type) where
  term : ∀ n, J n → D.X n
  closed : ∀ n i, D.d n (term n i) = 0

def ListOf.Spans (e : ListOf C J) : Prop :=
  ∀ n x, C.d (n+1) x = 0 → ∃ (s : Finset (J (n+1))) (a : J (n+1) → k) (y : C.X n),
    (∑ i ∈ s, a i • e.term (n+1) i) + C.d n y = x

def Matches (T : Data D J) (e : ListOf C J) (f : Chain C D) : Prop :=
  ∀ n i j, T.ev n i (f.app n (e.term n j)) = if i = j then 1 else 0

def ListOf.push (e : ListOf C J) (f : Chain C D) : ListOf D J where
  term n i := f.app n (e.term n i)
  closed n i := by rw [f.comm,e.closed,map_zero]

variable (T : Data D J) (e : ListOf C J) (f : Chain C D) (h : Matches T e f)
include h

theorem eval_sum (n) (s : Finset (J n)) (a : J n → k) (i : J n) :
    T.ev n i (f.app n (∑ j ∈ s, a j • e.term n j)) = if i ∈ s then a i else 0 := by
  unfold Matches at h
  simp only [map_sum,map_smul,h,smul_eq_mul,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_ite_eq]

theorem expansion (n : ℤ) (x : D.X (n+1)) (hx : D.d (n+1) x = 0) :
    ∃ (s : Finset (J (n+1))) (a : J (n+1) → k) (y : D.X n),
    f.app (n+1) (∑ i ∈ s, a i • e.term (n+1) i) + D.d n y = x := by
  obtain ⟨s,hs⟩ := T.finite _ x
  let a i := T.ev (n+1) i x
  let w := ∑ i ∈ s, a i • e.term (n+1) i
  have hc : C.d (n+1) w = 0 := by simp [w,e.closed]
  obtain ⟨y,hy⟩ := T.exactAt n (x - f.app _ w)
    (by rw [map_sub,hx,f.comm,hc,map_zero,zero_sub,neg_zero]) (by
      intro i
      rw [map_sub,sub_eq_zero]
      unfold w
      rw [eval_sum T e f h]
      split
      · rfl
      · exact hs i (by assumption))
  exact ⟨s,a,y,by rw [hy]; unfold w; abel⟩

theorem matches_quasi (hs : e.Spans) : Quasi f := by
  constructor
  · intro n x hx
    obtain ⟨s,a,y,hy⟩ := expansion T e f h n x hx
    exact ⟨∑ i ∈ s, a i • e.term (n+1) i,by simp [e.closed],y,hy⟩
  · rintro n z hz ⟨u,hu⟩
    obtain ⟨s,a,y,hy⟩ := hs n z hz
    have ha (i) (hi : i ∈ s) : a i = 0 := by
      rw [← hy,map_add,← f.comm] at hu
      have h' := congrArg (T.ev (n+1) i) hu
      rw [map_add,T.annihilate,T.annihilate,eval_sum T e f h,if_pos hi,add_zero] at h'
      exact h'.symm
    refine ⟨y,?_⟩
    rw [Finset.sum_eq_zero (fun i hi => by rw [ha i hi,zero_smul]),zero_add] at hy
    exact hy

omit h in
theorem matches_span (U : Data C J) (he : Matches U e (Chain.id C)) : e.Spans :=
  fun n x hx => expansion U e _ he n x hx

#print axioms matches_quasi
#print axioms matches_span
end
end HigherReconstruction.DiagonalTensor
