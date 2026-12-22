import HigherReconstruction.D5GeoCompletedChartLift
import HigherReconstruction.D5GeoCechRebase

/-! The actual disk face map has the required D-linearity: it is not
necessary to hypothesize a map over the new surface and separately
hypothesize its agreement with the given original restriction. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open scoped TensorProduct
open TensorProduct
universe u
variable {B O U D Z : Type u} [CommRing B] [CommRing O] [CommRing U] [CommRing D]
  [CommRing Z] [Algebra B O] [Algebra B U] [Algebra O D] [Algebra D Z] [Algebra U Z]
  {N P : Type u} [AddCommGroup N] [Module B N] [Module U N] [IsScalarTower B U N]
  [AddCommGroup P] [Module B P] [Module U P] [IsScalarTower B U P]
  [Module D (O ⊗[B] N)] [IsScalarTower O D (O ⊗[B] N)]
  [Module D (O ⊗[B] P)] [IsScalarTower O D (O ⊗[B] P)]
  (L : Square B O U D Z) (hN : Original L N) (hP : Original L P) (f : N →ₗ[U] P)

omit [IsScalarTower B U N] in
theorem act_tmul (h : Original L N) (u : U) (a : O) (n : N) :
    L.σ u • (a ⊗ₜ[B] n) = a ⊗ₜ[B] (u • n) := by
  rw [show a ⊗ₜ[B] n = a • ((1:O) ⊗ₜ[B] n) by
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one],
    ←IsScalarTower.algebraMap_smul D a,smul_comm (L.σ u),IsScalarTower.algebraMap_smul D a,
    h u n,TensorProduct.smul_tmul',smul_eq_mul,mul_one]

def diskRestriction (hN : Original L N) (hP : Original L P) (f : N →ₗ[U] P) :
    (O ⊗[B] N) →ₗ[D] (O ⊗[B] P) := by
  let g := (f.restrictScalars B).baseChange O
  refine { g.toAddMonoidHom with map_smul' := ?_ }
  change ∀ d : D, ∀ x, g (d • x) = d • g x
  apply L.generated (fun d => ∀ x, g (d • x) = d • g x)
  · intro a x
    rw [IsScalarTower.algebraMap_smul D a,IsScalarTower.algebraMap_smul D a,map_smul]
  · intro u x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [smul_add,map_add,hx,hy]
    | tmul a n =>
      rw [act_tmul L hN]
      change a ⊗ₜ[B] (f (u • n)) = L.σ u • (a ⊗ₜ[B] (f n))
      rw [act_tmul L hP,map_smul]
  · intro d e hd he x
    rw [add_smul,map_add,add_smul,hd,he]
  · intro d e hd he x
    rw [mul_smul,mul_smul,hd,he]

theorem diskRestriction_tmul (a : O) (n : N) :
    diskRestriction L hN hP f (a ⊗ₜ[B] n) = a ⊗ₜ[B] f n := rfl

theorem diskRestriction_face (x : O ⊗[B] N) :
    diskRestriction L hN hP f x = (f.restrictScalars B).lTensor O x := rfl

#print axioms act_tmul
#print axioms diskRestriction
#print axioms diskRestriction_face
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
end

/-! The extended D-action on endomorphisms is central on the nose.
This yields the algebra needed for the actual degree-zero Čech term
and for the marked algebra of global sections. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open scoped TensorProduct
open TensorProduct
universe u
variable {B O U D Z : Type u} [CommRing B] [CommRing O] [CommRing U] [CommRing D]
  [CommRing Z] [Algebra B O] [Algebra B U] [Algebra O D] [Algebra D Z] [Algebra U Z]
  {Γ : Type u} [Ring Γ] [Algebra B Γ] [Algebra U Γ]
  [Module D (O ⊗[B] Γ)] [IsScalarTower O D (O ⊗[B] Γ)]
  (L : Square B O U D Z) (h : Original L Γ)

def CentralAction (d : D) (Γ : Type u) [Ring Γ] [Algebra B Γ]
    [Module D (O ⊗[B] Γ)] : Prop :=
  ∀ x y : O ⊗[B] Γ, ((d • x) * y = d • (x * y)) ∧ (x * (d • y) = d • (x * y))

include h in
theorem central_section (d : D) : CentralAction (B:=B) (O:=O) d Γ := by
  apply L.generated (fun t => CentralAction (B:=B) (O:=O) t Γ)
  · intro a x y
    simp only [IsScalarTower.algebraMap_smul D a, smul_mul_assoc, mul_smul_comm, and_self]
  · intro u x y
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x z hx hz =>
      simp only [smul_add,add_mul,hx.1,hx.2,hz.1,hz.2,and_self]
    | tmul a m =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz =>
        simp only [smul_add,mul_add,hy.1,hy.2,hz.1,hz.2,and_self]
      | tmul b n =>
        simp only [act_tmul L h, Algebra.TensorProduct.tmul_mul_tmul,smul_mul_assoc,
          mul_smul_comm,and_self]
  · intro d e hd he x y
    rw [add_smul,add_smul,add_smul,add_mul,mul_add,(hd x y).1,(hd x y).2,(he x y).1,(he x y).2]
    exact ⟨rfl,rfl⟩
  · intro d e hd he x y
    rw [mul_smul,mul_smul,mul_smul,(hd (e • x) y).1,(hd x (e • y)).2,(he x y).1,(he x y).2]
    exact ⟨rfl,rfl⟩

def sectionAlgebra (h : Original L Γ) : Algebra D (O ⊗[B] Γ) :=
  Algebra.ofModule (fun d x y => (central_section L h d x y).1)
    (fun d x y => (central_section L h d x y).2)

#print axioms central_section
#print axioms sectionAlgebra
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
end

/-! Use the original augmentation and the original differentials. The
three compatibility equalities of the twice-base-change theorem are
now conclusions rather than hypotheses. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open scoped TensorProduct
open Cech
universe u
variable {B O U D Z : Type u} [CommRing B] [CommRing O] [CommRing U] [CommRing D]
  [CommRing Z] [Algebra B O] [Algebra B U] [Algebra O D] [Algebra D Z] [Algebra U Z]
  {Γ E : Type u} [Ring Γ] [Algebra B Γ] [Algebra U Γ] [IsScalarTower B U Γ]
  [Ring E] [Algebra B E] [Algebra U E] [IsScalarTower B U E]
  [Algebra D (O ⊗[B] Γ)] [IsScalarTower O D (O ⊗[B] Γ)]
  [Algebra D (O ⊗[B] E)] [IsScalarTower O D (O ⊗[B] E)]
  (L : Square B O U D Z) (hΓ : Original L Γ) (hE : Original L E) (i : Γ →ₐ[U] E)

def diskAugment (hΓ : Original L Γ) (hE : Original L E) (i : Γ →ₐ[U] E) :
    O ⊗[B] Γ →ₐ[D] O ⊗[B] E where
  toRingHom := (base O (i.restrictScalars B)).toRingHom
  commutes' d := by
    let g := diskRestriction L hΓ hE i.toLinearMap
    have h1 : g 1 = 1 := (base O (i.restrictScalars B)).map_one
    change g (algebraMap D (O ⊗[B] Γ) d) = _
    rw [Algebra.algebraMap_eq_smul_one,map_smul,h1,Algebra.algebraMap_eq_smul_one]

theorem diskAugment_tmul (a : O) (x : Γ) :
    diskAugment L hΓ hE i (a ⊗ₜ[B] x) = a ⊗ₜ[B] i x := rfl

variable {M : ℕ → Type u} [∀ n, AddCommGroup (M n)] [∀ n, Module B (M n)]
  [∀ n, Module U (M n)] [∀ n, IsScalarTower B U (M n)]
  [∀ n, Module D (O ⊗[B] M n)] [∀ n, IsScalarTower O D (O ⊗[B] M n)]
  (hM : ∀ n, Original L (M n))
  (d₀ : E →ₗ[U] M 0) (d : ∀ n, M n →ₗ[U] M (n+1))

theorem same_complex :
    Compatible O (i.restrictScalars B) (d₀.restrictScalars B) (fun n => (d n).restrictScalars B)
      (diskAugment L hΓ hE i) (diskRestriction L hE (hM 0) d₀)
      (fun n => diskRestriction L (hM n) (hM (n+1)) (d n)) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

variable (R : Type u) [CommRing R] [Algebra D R] [Module.Flat D R]

theorem completed_same_complex
    (exact : Augmented (i.restrictScalars B).toLinearMap (d₀.restrictScalars B)
      (fun n => (d n).restrictScalars B))
    (bound : Bounded M) (flat : ∀ n, Module.Flat B (M n)) :
    Completed (M:=fun n => O ⊗[B] M n) R (diskAugment L hΓ hE i)
      (diskRestriction L hE (hM 0) d₀)
      (fun n => diskRestriction L (hM n) (hM (n+1)) (d n)) :=
  twice O exact bound flat (same_complex L hΓ hE i hM d₀ d) R

#print axioms diskAugment
#print axioms same_complex
#print axioms completed_same_complex
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
end
