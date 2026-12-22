import HigherReconstruction.PeifferOrdPrepend
import HigherReconstruction.PeifferOrdAugment

/-! # Realizing ordinary syzygies by bounded K-projective dg resolutions -/
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR.Ord
open HHPrimitive COS HHBarMap MulOpposite
open BarTriangular BarDesuspension BarCoderivation
universe u
variable {k Λ I X Y : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  {M : Model k I Λ} {P : DGSide M Λ}
  [AddCommGroup X] [Module k X] [Module Λᵐᵒᵖ X] [IsScalarTower k Λᵐᵒᵖ X]
  [AddCommGroup Y] [Module k Y]

variable {F : Type u} [AddCommGroup F] [Module k F] [Module Λᵐᵒᵖ F] [IsScalarTower k Λᵐᵒᵖ F]
  (i : X →ₗ[Λᵐᵒᵖ] F) (D : Resolution P (rightAct k Λ X))

variable [Module Λᵐᵒᵖ Y] [IsScalarTower k Λᵐᵒᵖ Y] (h : Shape P)
  [Module.Projective Λᵐᵒᵖ F] (p : F →ₗ[Λᵐᵒᵖ] Y)
  (inj : Function.Injective i) (onto : Function.Surjective p)
  (exactness : ∀ y, p y = 0 ↔ ∃ x, i x = y)

def combine : Resolution P (rightAct k Λ Y) where
  X := F × D.X
  dg := prepend i D
  spans := spans i D
  projective := projective_prepend i D h
  ε := (p.restrictScalars k).comp (LinearMap.fst k F D.X)
  homogeneous := by
    constructor
    · rintro ⟨x,z⟩ b
      exact map_smul p (op (P.π b)) x
    · rintro j ⟨x,z⟩ hz
      rw [add_zero]
      change p x ∈ (single P Y).weight j
      by_cases hj : j=0
      · subst j; exact at_zero _
      · rw [off_zero (P:=P) (X:=F) (x:=x) hj hz.1,map_zero];exact Submodule.zero_mem _
  chain y := (exactness _).mpr ⟨D.ε y.2,rfl⟩
  lift y := by
    obtain ⟨x,e⟩ := onto y
    refine ⟨(x,0),⟨at_zero _,Submodule.zero_mem _⟩,?_,e⟩
    rw [δ_pair,map_zero,map_zero,map_zero,neg_zero]
    rfl
  reflect := by
    rintro j ⟨x,z⟩ hz cyc ker
    exact reflect i D inj j x z hz cyc ((exactness x).mp ker)

theorem prepend_bound {n : ℕ} (d : Bounded D n) :
    Bounded (combine i D h p inj onto exactness) (n+1) :=
  bound i D d

open FiniteQuotient (Syzygy)
include h in
theorem realize (n : ℕ) (s : Syzygy Λᵐᵒᵖ n X) :
    ∃ E : Resolution P (rightAct k Λ X), Bounded E n := by
  induction n generalizing X with
  | zero =>
    haveI : Module.Projective Λᵐᵒᵖ X := s
    exact ⟨base h X,base_bounded (X:=X) h⟩
  | succ n ih =>
    let a : (X →₀ Λᵐᵒᵖ) →ₗ[Λᵐᵒᵖ] X := Finsupp.linearCombination Λᵐᵒᵖ id
    have surj : Function.Surjective a := by
      intro x
      exact ⟨Finsupp.single x 1,by simp [a]⟩
    obtain ⟨E,b⟩ := ih (X:=LinearMap.ker a) (s _ a surj)
    let u := (LinearMap.ker a).subtype
    have eq (y : X →₀ Λᵐᵒᵖ) : a y = 0 ↔ ∃ x, u x = y :=
      ⟨fun hy => ⟨⟨y,hy⟩,rfl⟩,fun ⟨x,e⟩ => e ▸ x.property⟩
    exact ⟨combine u E h a (LinearMap.ker a).subtype_injective surj eq, bound u E b⟩

#print axioms combine
#print axioms realize
end HigherReconstruction.PeifferBar.NCCR.Ord

