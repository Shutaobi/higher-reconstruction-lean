import HigherReconstruction.D5GeoCompletedChartFlat
import Mathlib.RingTheory.TensorProduct.Basic

/-! The Čech term is the endomorphism algebra of the actual pulled-back
projective module, not just an additive tensor model. The local map
is the canonical change of scalars. The inverse reads images of a
finite projective frame, then reconstructs using its dual coordinates.
No flatness is imposed on the new scalar ring. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open scoped TensorProduct
open Module
universe u
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 260000

section
variable {T : Type u} [CommRing T] (S : Type u) [CommRing S] [Algebra T S]
    {V : Type u} [AddCommGroup V] [Module T V]

theorem end_tmul (a : S) (f : End T V) :
    LinearMap.tensorProductEnd T S V (a ⊗ₜ[T] f) = a • f.baseChange S := rfl

abbrev rankMap (φ : V →ₗ[T] T) : V →ₗ[T] End T V := LinearMap.smulRightₗ φ

theorem rank_tmul (φ : V →ₗ[T] T) (y : S ⊗[T] V) (x : V) :
    LinearMap.tensorProductEnd T S V ((rankMap φ).baseChange S y) ((1:S) ⊗ₜ[T] x) =
      φ x • y := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,smul_add,ha,hb]
  | tmul s v =>
    rw [LinearMap.baseChange_tmul,end_tmul,LinearMap.smul_apply,LinearMap.baseChange_tmul]
    change s • ((1:S) ⊗ₜ[T] (φ x • v)) = _
    rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one,
      TensorProduct.smul_tmul',TensorProduct.smul_tmul]

variable {n : ℕ} (v : Fin n → V) (φ : Fin n → V →ₗ[T] T)
    (frame : ∀ x : V, ∑ j, φ j x • v j = x)

def recoverEnd (f : End S (S ⊗[T] V)) : S ⊗[T] End T V :=
  ∑ j, (rankMap (φ j)).baseChange S (f ((1:S) ⊗ₜ[T] v j))

include frame in
theorem recover_left (x : S ⊗[T] End T V) :
    recoverEnd S v φ (LinearMap.tensorProductEnd T S V x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp [recoverEnd]
  | add x y hx hy =>
    rw [map_add,show ∀ a b, recoverEnd S v φ (a+b) = recoverEnd S v φ a + recoverEnd S v φ b by
      intros; simp only [recoverEnd,LinearMap.add_apply,map_add,Finset.sum_add_distrib],hx,hy]
  | tmul s f =>
    have hv : ∑ j, rankMap (φ j) (f (v j)) = f := by
      apply LinearMap.ext
      intro x
      rw [LinearMap.sum_apply]
      change ∑ j, φ j x • f (v j) = f x
      simp only [←map_smul,←map_sum,frame]
    simp only [recoverEnd,end_tmul,LinearMap.smul_apply,LinearMap.baseChange_tmul,
      TensorProduct.smul_tmul',smul_eq_mul,mul_one,← TensorProduct.tmul_sum,hv]

include frame in
theorem recover_right (f : End S (S ⊗[T] V)) :
    LinearMap.tensorProductEnd T S V (recoverEnd S v φ f) = f := by
  apply LinearMap.ext
  intro y
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul s x =>
    rw [show s ⊗ₜ[T] x = s • ((1:S) ⊗ₜ[T] x) by
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one],map_smul,map_smul]
    apply congrArg (s • ·)
    rw [recoverEnd,map_sum,LinearMap.sum_apply]
    calc
      _ = ∑ j, f ((1:S) ⊗ₜ[T] (φ j x • v j)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [rank_tmul,← TensorProduct.smul_tmul,← TensorProduct.smul_tmul',
          LinearMap.map_smul_of_tower]
      _ = _ := by rw [←map_sum,←TensorProduct.tmul_sum,frame]

variable (T V) [Module.Finite T V] [Module.Projective T V]

def projectiveEnd : S ⊗[T] End T V ≃ₐ[S] End S (S ⊗[T] V) := by
  apply AlgEquiv.ofBijective (LinearMap.tensorProductEnd T S V)
  obtain ⟨k,p,hp⟩ := Module.Finite.exists_fin' T V
  obtain ⟨i,h⟩ := (Module.Projective.iff_split_of_projective p hp).mp inferInstance
  let b := Pi.basisFun T (Fin k)
  let u := fun j => p (b j)
  let l := fun j => (b.coord j).comp i
  have fr : ∀ x, ∑ j, l j x • u j = x := by
    intro x
    change ∑ j, (b.repr (i x)) j • p (b j) = x
    simp only [←map_smul,←map_sum,b.sum_repr]
    exact LinearMap.congr_fun h x
  exact ⟨Function.LeftInverse.injective (recover_left S u l fr),
    Function.RightInverse.surjective (recover_right S u l fr)⟩

theorem projectiveEnd_original (f : End T V) :
    projectiveEnd T S V ((1:S) ⊗ₜ[T] f) = f.baseChange S :=
  (end_tmul S 1 f).trans (one_smul _ _)
end

section
variable {B : Type u} [CommRing B] (A T : Type u) [CommRing A] [CommRing T]
    [Algebra B A] [Algebra B T] (E : Type u) [Ring E] [Algebra T E] [Algebra B E]
    [IsScalarTower B T E]

def chartTensor : A ⊗[B] E ≃+ (T ⊗[B] A) ⊗[T] E :=
  (TensorProduct.comm B A E).toAddEquiv.trans
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange B T T E A).symm.toAddEquiv.trans
      (TensorProduct.comm T E (T ⊗[B] A)).toAddEquiv)

theorem chartTensor_tmul (a : A) (e : E) :
    chartTensor (B:=B) A T E (a ⊗ₜ[B] e) = ((1:T) ⊗ₜ[B] a) ⊗ₜ[T] e := rfl

def chartTensorRing : A ⊗[B] E ≃+* (T ⊗[B] A) ⊗[T] E where
  __ := chartTensor (B:=B) A T E
  map_mul' x y := by
    change chartTensor (B:=B) A T E (x * y) = chartTensor (B:=B) A T E x * chartTensor (B:=B) A T E y
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x z hx hz => simp only [add_mul,map_add,hx,hz]
    | tmul a e =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz => simp only [mul_add,map_add,hy,hz]
      | tmul b f =>
        rw [Algebra.TensorProduct.tmul_mul_tmul,chartTensor_tmul,chartTensor_tmul,
          chartTensor_tmul,Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul,one_mul]

variable (V : Type u) [AddCommGroup V] [Module T V] [Module B V]
    [IsScalarTower B T V] [Module.Finite T V] [Module.Projective T V]

def chartEnd : A ⊗[B] End T V ≃+* End (T ⊗[B] A) ((T ⊗[B] A) ⊗[T] V) :=
  (chartTensorRing (B:=B) A T (End T V)).trans
    (projectiveEnd T (T ⊗[B] A) V).toRingEquiv

theorem chartEnd_original (f : End T V) :
    chartEnd (B:=B) A T V ((1:A) ⊗ₜ[B] f) = f.baseChange (T ⊗[B] A) :=
  projectiveEnd_original T (T ⊗[B] A) V f

theorem chartEnd_original_apply (f : End T V) (s : T ⊗[B] A) (v : V) :
    chartEnd (B:=B) A T V ((1:A) ⊗ₜ[B] f) (s ⊗ₜ[T] v) = s ⊗ₜ[T] f v := by
  rw [chartEnd_original,LinearMap.baseChange_tmul]
end

#print axioms rank_tmul
#print axioms recover_left
#print axioms recover_right
#print axioms projectiveEnd_original
#print axioms chartTensorRing
#print axioms chartEnd_original_apply
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
