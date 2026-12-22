import HigherReconstruction.DiagonalStableCech
import HigherReconstruction.DiagonalIntegerSign
import HigherReconstruction.DiagonalDualColumns

/-!
# Genuine Hom differential for equal-curvature graded factorizations

The Hom terms are submodules of actual S-linear maps; the differential
is the graded commutator. A source homotopy killing a scalar c induces
a degree −1 homotopy by signed precomposition. No L-linearity of this
homotopy is claimed or needed for acyclicity of the underlying complex.
-/

namespace HigherReconstruction.DiagonalCurved
noncomputable section
open DiagonalTower DiagonalWeights DiagonalCech DiagonalDual
universe u v w

structure Object (A : Type u) (S : Type v) [CommRing A] [CommRing S] [Algebra A S]
    (M : Type w) [AddCommGroup M] [Module A M] [Module S M] (p : S) where
  part : ℤ → Submodule A M
  D : Module.End S M
  homogeneous : ∀ n x, x ∈ part n → D x ∈ part (n+1)
  square : ∀ x, D (D x) = p • x

variable {A : Type u} {S : Type v} [CommRing A] [CommRing S] [Algebra A S]
    {M N : Type w} [AddCommGroup M] [Module A M] [Module S M] [IsScalarTower A S M]
    [AddCommGroup N] [Module A N] [Module S N] [IsScalarTower A S N]
    {p : S} (U : Object A S M p) (V : Object A S N p)

def homPart (n : ℤ) : Submodule A (M →ₗ[S] N) where
  carrier := {f | ∀ m x, x ∈ U.part m → f x ∈ V.part (m+n)}
  zero_mem' := fun _ _ _ => Submodule.zero_mem _
  add_mem' := fun hf hg m x hx => Submodule.add_mem _ (hf m x hx) (hg m x hx)
  smul_mem' := fun c _ hf m x hx => Submodule.smul_mem _ c (hf m x hx)

def raw (n : ℤ) (f : M →ₗ[S] N) : M →ₗ[S] N :=
  V.D.comp f - twist n (f.comp U.D)

omit [IsScalarTower A S M] [IsScalarTower A S N] in
theorem raw_apply (n : ℤ) (f : M →ₗ[S] N) (x : M) :
    raw U V n f x = V.D (f x) - twist n (f (U.D x)) := by
  rw [raw,LinearMap.sub_apply,LinearMap.comp_apply,twist_apply,LinearMap.comp_apply]

omit [IsScalarTower A S M] [IsScalarTower A S N] in
theorem raw_square (n : ℤ) (f : M →ₗ[S] N) (x : M) : raw U V (n+1) (raw U V n f) x = 0 := by
  simp only [raw_apply,twist_succ,map_sub,V.square,U.square,map_smul]
  unfold twist
  split
  · abel
  · simp only [map_neg]; abel

omit [IsScalarTower A S M] in
theorem raw_mem (n : ℤ) (f : homPart U V n) : raw U V n f.val ∈ homPart U V (n+1) := by
  intro m x hx
  rw [raw_apply]
  apply Submodule.sub_mem
  · rw [← add_assoc]
    exact V.homogeneous _ _ (f.property m x hx)
  · have h := f.property (m+1) _ (U.homogeneous m x hx)
    rw [show m+1+n=m+(n+1) by omega] at h
    unfold twist
    split
    · exact h
    · exact Submodule.neg_mem _ h

def d (n : ℤ) : homPart U V n →ₗ[A] homPart U V (n+1) where
  toFun f := ⟨raw U V n f.val,raw_mem U V n f⟩
  map_add' f g := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change raw U V n (f.val+g.val) x = raw U V n f.val x + raw U V n g.val x
    simp only [raw_apply,LinearMap.add_apply,map_add]
    unfold twist
    split <;> abel
  map_smul' a f := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change raw U V n (a • f.val) x = a • raw U V n f.val x
    simp only [raw_apply,LinearMap.smul_apply,smul_sub]
    rw [← IsScalarTower.algebraMap_smul S a, map_smul, IsScalarTower.algebraMap_smul]
    unfold twist
    split <;> simp only [smul_neg]

def hom : Cochain.{u,w} A where
  X n := homPart U V n
  d := d U V
  dd n f := Subtype.ext (LinearMap.ext (raw_square U V n f.val))

omit [IsScalarTower A S M] in
theorem hom_apply (n : ℤ) (f : (hom U V).X n) (x : M) :
    ((hom U V).d n f).val x = V.D (f.val x) - twist n (f.val (U.D x)) :=
  raw_apply U V n f.val x

structure Kills (c : A) where
  H : Module.End S M
  degree : ∀ n x, x ∈ U.part n → H x ∈ U.part (n-1)
  eqn : ∀ x, U.D (H x) + H (U.D x) = c • x

variable {c : A} (K : Kills U c)

def preH (n : ℤ) : homPart U V (n+1) →ₗ[A] homPart U V n where
  toFun f := ⟨twist (n+1) (f.val.comp K.H),by
    intro m x hx
    have h := f.property (m-1) _ (K.degree m x hx)
    rw [show m-1+(n+1)=m+n by omega] at h
    rw [twist_apply,LinearMap.comp_apply]
    unfold twist
    split
    · exact h
    · exact Submodule.neg_mem _ h⟩
  map_add' f g := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change twist (n+1) ((f.val+g.val).comp K.H) x =
      twist (n+1) (f.val.comp K.H) x + twist (n+1) (g.val.comp K.H) x
    unfold twist
    split <;> simp only [LinearMap.neg_apply,LinearMap.comp_apply,LinearMap.add_apply,neg_add]
  map_smul' a f := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change twist (n+1) ((a • f.val).comp K.H) x = a • twist (n+1) (f.val.comp K.H) x
    unfold twist
    split <;> simp only [LinearMap.neg_apply,LinearMap.comp_apply,LinearMap.smul_apply,smul_neg]

omit [IsScalarTower A S M] in
theorem preH_apply (n : ℤ) (f : (hom U V).X (n+1)) (x : M) :
    (preH U V K n f).val x = twist (n+1) (f.val (K.H x)) :=
  twist_apply _ _ _

def preNull : NullAction (hom U V) c where
  H := preH U V K
  eqn n f := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change ((hom U V).d n (preH U V K n f)).val x +
      (preH U V K (n+1) ((hom U V).d (n+1) f)).val x = c • f.val x
    have h : f.val (U.D (K.H x)) + f.val (K.H (U.D x)) = c • f.val x := by
      rw [← map_add,K.eqn,← IsScalarTower.algebraMap_smul S c,map_smul, IsScalarTower.algebraMap_smul]
    rw [hom_apply,preH_apply,preH_apply,preH_apply,hom_apply,← h]
    simp only [twist_succ]
    unfold twist
    split <;> simp only [map_neg] <;> abel

#print axioms raw_square
#print axioms hom
#print axioms preNull
end
end HigherReconstruction.DiagonalCurved

