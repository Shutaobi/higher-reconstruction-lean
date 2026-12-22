import HigherReconstruction.GFHead
import HigherReconstruction.FONil
import HigherReconstruction.D5GeoRanks
import HigherReconstruction.DiagonalPointIdeal

/-!
The arrow ideal and primitive labelled summands of the *ordinary* special
D5 preprojective presentation. In particular, no separate choice of McKay
modules or primitive vertices is used.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Relabel.Surface

open Edge Vanish Length Summands
open scoped BigOperators
universe u
variable {K B : Type u} [Field K] [Ring B] [Algebra K B]
variable {D : Diagram (0 : Weyl.Vec K) B}

private def positive (D : Diagram (0 : Weyl.Vec K) B) (n : ℕ) : Submodule K B :=
  Submodule.span K {x | ∃ w : List Edge, n ≤ w.length ∧ (w.map D.X).prod = x}

private theorem word_mem (w : List Edge) {n : ℕ} (hw : n ≤ w.length) :
    (w.map D.X).prod ∈ positive D n :=
  Submodule.subset_span ⟨w,hw,rfl⟩

private theorem path_word (i : V) (w : List Edge) (hw : w ≠ []) :
    path D i w = 0 ∨ path D i w = (w.map D.X).prod := by
  induction w with
  | nil => exact (hw rfl).elim
  | cons a w ih =>
    cases w with
    | nil =>
      rw [path_cons,path_nil]
      by_cases h : src (rev a) = i
      · right
        rw [←h,D.target]
        simp
      · left
        calc
          _ = (D.X a * D.E (src (rev a))) * D.E i := by rw [D.target]
          _ = 0 := by rw [mul_assoc,D.ortho,if_neg h,mul_zero]
    | cons b w =>
      rcases ih (by simp) with hl | hr
      · left
        rw [path_cons,hl,mul_zero]
      · right
        rw [path_cons,hr]
        simp only [List.map_cons,List.prod_cons]

private theorem positive_mul {m n : ℕ} {x y : B}
    (hx : x ∈ positive D m) (hy : y ∈ positive D n) : x*y ∈ positive D (m+n) := by
  refine Submodule.span_induction (p:=fun x _ => x*y ∈ positive D (m+n)) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨w,hw,rfl⟩
    refine Submodule.span_induction
      (p:=fun y _ => (w.map D.X).prod*y ∈ positive D (m+n)) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨v,hv,rfl⟩
      rw [←List.prod_append,←List.map_append]
      apply word_mem
      rw [List.length_append]
      exact Nat.add_le_add hw hv
    · simp
    · intro a b _ _ ha hb
      rw [mul_add]
      exact (positive D _).add_mem ha hb
    · intro r a _ ha
      rw [mul_smul_comm]
      exact (positive D _).smul_mem r ha
  · simp
  · intro a b _ _ ha hb
    rw [add_mul]
    exact (positive D _).add_mem ha hb
  · intro r a _ ha
    rw [smul_mul_assoc]
    exact (positive D _).smul_mem r ha

private theorem positive_killed {x : B} (hx : x ∈ positive D 12) : x = 0 := by
  refine Submodule.span_induction (p:=fun x _ => x=0) ?_ rfl ?_ ?_ hx
  · rintro _ ⟨w,hw,rfl⟩
    have h : Centered D := centered D (fun _ => map_zero _)
    exact Vanish.nilpotent h w hw
  · intro a b _ _ ha hb
    rw [ha,hb,zero_add]
  · intro r a _ ha
    rw [ha,smul_zero]

variable (p : Presented D)

def vertexRead : B →+* (V → K) where
  toFun x i := χ p i x
  map_zero' := funext fun i => map_zero (χ p i)
  map_one' := funext fun i => map_one (χ p i)
  map_add' x y := funext fun i => map_add (χ p i) x y
  map_mul' x y := funext fun i => map_mul (χ p i) x y

def arrowIdeal : Ideal B := RingHom.ker (vertexRead p)

instance arrowIdeal_two : (arrowIdeal p).IsTwoSided :=
  inferInstanceAs (RingHom.ker (vertexRead p)).IsTwoSided

theorem arrow_mem (a : Edge) : D.X a ∈ arrowIdeal p := by
  exact RingHom.mem_ker.mpr (funext (fun i => χ_a p i a))

private theorem χ_word (i : V) (w : List Edge) (hw : w ≠ []) :
    χ p i (w.map D.X).prod = 0 := by
  cases w with
  | nil => exact (hw rfl).elim
  | cons a w => rw [List.map_cons,List.prod_cons,map_mul,χ_a,zero_mul]

private def head : B →ₗ[K] B :=
  ∑ i : V, (χ p i).toLinearMap.smulRight (D.E i)

private theorem head_apply (x : B) :
    head p x = ∑ i : V, χ p i x • D.E i := by
  simp only [head,LinearMap.sum_apply,LinearMap.smulRight_apply,AlgHom.toLinearMap_apply]

private theorem head_e (i : V) : head p (D.E i) = D.E i := by
  rw [head_apply,Finset.sum_eq_single i]
  · rw [χ_e,if_pos rfl,one_smul]
  · intro j _ hji
    rw [χ_e,if_neg hji,zero_smul]
  · simp

private theorem sub_head_mem (x : B) : x - head p x ∈ positive D 1 := by
  let f : B →ₗ[K] B := LinearMap.id - head p
  change f x ∈ positive D 1
  have hx : x ∈ layer D 11 := by rw [bounded p]; exact Submodule.mem_top
  refine Submodule.span_induction (p:=fun y _ => f y ∈ positive D 1) ?_ ?_ ?_ ?_ hx
  · intro y hy
    obtain ⟨i,w,_,rfl⟩ := Set.mem_iUnion.mp hy
    cases w with
    | nil =>
      change path D i [] - head p (path D i []) ∈ positive D 1
      rw [path_nil,head_e,sub_self]
      exact (positive D _).zero_mem
    | cons a w =>
      change f (path D i (a::w)) ∈ positive D 1
      rcases path_word (D:=D) i (a::w) (by simp) with h | h
      · rw [h,map_zero]
        exact (positive D _).zero_mem
      · rw [h]
        change (List.map D.X (a::w)).prod - head p (List.map D.X (a::w)).prod ∈ positive D 1
        have hs : head p (List.map D.X (a::w)).prod = 0 := by
          rw [head_apply]
          apply Finset.sum_eq_zero
          intro j _
          rw [χ_word p j (a::w) (by simp),zero_smul]
        rw [hs,sub_zero]
        exact word_mem (D:=D) (a::w) (by simp)
  · change f 0 ∈ positive D 1
    rw [map_zero]
    exact (positive D _).zero_mem
  · intro a b _ _ ha hb
    rw [map_add]
    exact (positive D _).add_mem ha hb
  · intro r a _ ha
    rw [map_smul]
    exact (positive D _).smul_mem r ha

private theorem kernel_positive {x : B} (hx : x ∈ arrowIdeal p) : x ∈ positive D 1 := by
  have e : vertexRead p x = 0 := RingHom.mem_ker.mp hx
  have χ0 (i : V) : χ p i x = 0 := congrFun e i
  simpa only [head_apply,χ0,zero_smul,Finset.sum_const_zero,sub_zero] using sub_head_mem p x

theorem arrowIdeal_le {J : Ideal B} [J.IsTwoSided] (h : ∀ a, D.X a ∈ J) :
    arrowIdeal p ≤ J := by
  intro x hx
  refine Submodule.span_induction (p:=fun x _ => x ∈ J) ?_ J.zero_mem ?_ ?_ (kernel_positive p hx)
  · rintro _ ⟨w,hw,rfl⟩
    cases w with
    | nil => simp at hw
    | cons a w =>
      rw [List.map_cons,List.prod_cons]
      exact J.mul_mem_right _ (h a)
  · intro a b _ _ ha hb
    exact J.add_mem ha hb
  · intro r a _ ha
    rw [Algebra.smul_def]
    exact J.mul_mem_left _ ha

private theorem list_positive (xs : List B) (h : ∀ a ∈ xs, a ∈ arrowIdeal p) :
    xs.prod ∈ positive D xs.length := by
  induction xs with
  | nil => exact word_mem (D:=D) [] (Nat.zero_le 0)
  | cons x xs ih =>
    rw [List.prod_cons,List.length_cons,Nat.add_comm xs.length 1]
    exact positive_mul (kernel_positive p (h x (List.mem_cons_self)))
      (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))

theorem arrowIdeal_pow : (arrowIdeal p)^12 = ⊥ := by
  apply HigherReconstruction.PointRecovery.Corner.words_kill _ 12
  intro xs h hl
  apply positive_killed (D:=D)
  rw [←hl]
  exact list_positive p xs h

private theorem idempotent_in_arrowIdeal {x : B} (hx : x*x=x) (hI : x ∈ arrowIdeal p) :
    x=0 := by
  have h := Ideal.pow_mem_pow hI 12
  rw [arrowIdeal_pow p] at h
  exact (show IsIdempotentElem x from hx).eq_zero_of_isNilpotent
    ⟨12,by simpa only [Submodule.mem_bot] using h⟩

include p in
theorem primitive (i : V) : Primitive (D.E i) := by
  refine ⟨D.idem i,?_,?_⟩
  · intro h
    have e := congrArg (χ p i) h
    rw [χ_e,if_pos rfl,map_zero] at e
    exact one_ne_zero e
  · intro x hx
    have other (j : V) (hji : j ≠ i) : χ p j x = 0 := by
      have e := congrArg (χ p j) hx.2.1
      rw [map_mul,χ_e,if_neg hji,zero_mul] at e
      exact e.symm
    have idem := congrArg (χ p i) hx.1
    rw [map_mul] at idem
    have e : χ p i x = 0 ∨ χ p i x = 1 := by
      have c : χ p i x * (χ p i x - 1) = 0 := by
        rw [mul_sub,mul_one,idem,sub_self]
      rcases mul_eq_zero.mp c with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h)
    rcases e with e | e
    · left
      apply idempotent_in_arrowIdeal p hx.1
      apply RingHom.mem_ker.mpr
      funext j
      change χ p j x = 0
      by_cases h : j=i
      · subst j
        exact e
      · exact other j h
    · right
      have ht : (D.E i-x)*(D.E i-x) = D.E i-x := by
        rw [sub_mul,mul_sub,mul_sub,D.idem,hx.2.1,hx.2.2,hx.1,sub_self,sub_zero]
      have hs : D.E i-x ∈ arrowIdeal p := by
        apply RingHom.mem_ker.mpr
        funext j
        change χ p j (D.E i-x) = 0
        rw [map_sub,χ_e]
        by_cases h : j=i
        · subst j; rw [if_pos rfl,e,sub_self]
        · rw [if_neg h,other j h,sub_self]
      exact (sub_eq_zero.mp (idempotent_in_arrowIdeal p ht hs)).symm

include p in
theorem basic : Basic D.E := by
  refine ⟨primitive p,?_⟩
  rintro i j ⟨a,b,ha,hb⟩
  by_contra h
  have ea := congrArg (χ p i) ha
  have eb := congrArg (χ p i) hb
  rw [map_mul,χ_e,if_pos rfl] at ea
  rw [map_mul,χ_e,if_neg h] at eb
  exact one_ne_zero (ea.symm.trans ((mul_comm _ _).trans eb))

#print axioms arrow_mem
#print axioms arrowIdeal_le
#print axioms arrowIdeal_pow
#print axioms primitive
#print axioms basic

end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Relabel.Surface
end
