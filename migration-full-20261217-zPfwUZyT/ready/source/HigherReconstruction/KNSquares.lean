import HigherReconstruction.KNNatural
import HigherReconstruction.KJBase

/-! Separate the two H⁰ squares: coherent quotient versus Γ, and inverse-to-cokernel on closed morphisms. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF.ProbeModel
open PointRecovery.Morita PointRecovery.Morita.Z2 DiagonalRight DiagonalRect
open HHPrimitive Roll Unroll
universe u v
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000
set_option synthInstance.maxHeartbeats 170000
variable {k S : Type u} [Field k] [CommRing S] [Algebra k S] {m n : ℕ}
  {i j l : ℤ}
open FiniteQuotient.Recognition.Periodic
variable {R M : Type u} [CommRing R] [Algebra S R] [AddCommGroup M] [Module R M]
  [Module S M] [IsScalarTower S R M] (h : Hyp S R)
open Assemble HigherReconstruction.Periodic HigherReconstruction.FiniteQuotient
variable {h} {Y : Cat.World.{u,u+1} k}
  {Γ : ∀ (V : Type u) [AddCommGroup V] [Module R V] [Module.Finite R V], Y.O}
  (o : Orlov h Y Γ) (image : ExactImage R Y.G Γ) (F : MF S h.w m n)

open Characteristic.K.HExt.Polar
variable [Algebra k R] {C D : Category.{u,u,u+1} k}
  (P : BRTV.Projection R C)
  (u₀ : Y.enhancement.dg.Embedding C.dg)
  (v₀ : (world k h.w).dg.Embedding D.dg) (r : Route C D)

/-- EP §2.7's w-flatness at the two actual terms of this probe. -/
theorem regular_parts (h : Hyp S R) (F : MF S h.w m n) :
    Function.Injective (fun x : (X F).obj.part 0 => h.w • x) ∧
    Function.Injective (fun x : (X F).obj.part (-1) => h.w • x) := by
  constructor
  · intro x y e
    let u := (finite F).unpackE (basis S n) (basis S m)
    apply u.injective
    apply h.cancel n
    exact (map_smul u h.w x).symm.trans ((congrArg u e).trans (map_smul u h.w y))
  · intro x y e
    let u := (finite F).unpackO (basis S n) (basis S m)
    apply u.injective
    apply h.cancel m
    exact (map_smul u h.w x).symm.trans ((congrArg u e).trans (map_smul u h.w y))

def coherent (h : Hyp S R) (F : MF S h.w m n) : BRTV.Coh R where
  M := Fold.cok (X F)
  mod := modR h (X F)
  finite := finR h (X F)

def quotientLabel (y : F.ZE k) :
    C.dg.Hom (P.atModule (coherent h F)) (P.atModule (coherent h F)) 0 :=
  P.fromMap (M:=coherent h F) (N:=coherent h F) (probeEnd (h:=h) y)

/-- A single H⁰ comparison between the two coherent projection models
that is natural on this family, not just on the objects. -/
def ΓSquare : Prop :=
  letI := modR h (X F)
  letI := finR h (X F)
  let V := Γ (Fold.cok (X F))
  ∃ d : C.dg.Match (u₀.obj V) (P.atModule (coherent h F)),
    ∀ y : F.ZE k, Along d (push u₀ V (sLabel image F) y)
      (quotientLabel F P y)

/-- The chosen inverse-to-cokernel route respects the corresponding
arrows. Not inferred from unmarked equivalence alone. -/
def OrlovSquare : Prop :=
  OnArrows r (P.atModule (coherent h F)) (v₀.obj (X F))
    (quotientLabel F P) (push v₀ (X F) mLabel)

theorem identity_class (C : Category.{u,u,u+1} k) (x : C.Obj) (a : C.dg.Hom x x 0) :
    DiagonalClasses.onH (C.dg.identity.f x x) 0 a = a := by
  obtain ⟨z,rfl⟩ := (DiagonalClasses.exacts _ _).mkQ_surjective a
  rfl

theorem squares (a : ΓSquare image F P u₀) (b : OrlovSquare F P v₀ r) :
    letI := modR h (X F)
    letI := finR h (X F)
    let V := Γ (Fold.cok (X F))
    OnArrows ((Route.identityLeg C).trans r) (u₀.obj V) (v₀.obj (X F))
      (push u₀ V (sLabel image F)) (push v₀ (X F) mLabel) := by
  letI := modR h (X F)
  letI := finR h (X F)
  let V := Γ (Fold.cok (X F))
  refine ⟨P.atModule (coherent h F),quotientLabel F P,?_,b⟩
  obtain ⟨d,hd⟩ := a
  refine ⟨d,fun y => ?_⟩
  change Along d (DiagonalClasses.onH (C.dg.identity.f (u₀.obj V) (u₀.obj V)) 0
    (push u₀ V (sLabel image F) y)) (quotientLabel F P y)
  rw [identity_class C]
  exact hd y

#print axioms regular_parts
#print axioms quotientLabel
#print axioms identity_class
#print axioms squares

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF.ProbeModel
end


/-! The two local H⁰ squares for the literal four-variable Equation give exactly the marked comparison. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four
open D5Contact.Formal.Geometry Fibre.MF ResidueDual.Node.Chart PointRecovery.Morita
open Characteristic.K.HExt.Polar
open Periodic DiagonalRight
set_option maxRecDepth 13000
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
variable {I k R : Type} [Field k] [CommRing R] [Algebra k R]
  (E : Equation k I R)
local notation "S₄" => MvPowerSeries I k
local notation "P₀" => BRTV.Fibre.ofEquiv E.coords
open ProbeModel FiniteQuotient

namespace Models
variable [DecidableEq I] [Fintype I] {m n : ℕ} {E}
  {Y : Cat.World.{0,1} k}
  {Γ : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N], Y.O}
  (p : Models E Y Γ) (image : ExactImage R Y.G Γ)
  (F : HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF (MvPowerSeries I k) E.F m n)

omit [DecidableEq I] [Fintype I] in
theorem same_coherent :
    letI := ambientAlgebra E
    ProbeModel.coherent (hyp E) F = (BRTV.Fibre.ofEquiv E.coords).cokernel (ProbeModel.X F) := rfl

theorem natural :
    letI := ambientAlgebra E
    ΓSquare (h:=hyp E) image F p.singular.coh p.includeΓ →
    OrlovSquare (h:=hyp E) F p.singular.coh p.matrix.includeFree
      (p.orlov.forward (BRTV.affine E.nz)) →
    p.source.Natural image F :=
  letI := ambientAlgebra E
  ProbeModel.squares (h:=hyp E) image F p.singular.coh p.includeΓ p.matrix.includeFree
    (p.orlov.forward (BRTV.affine E.nz))

#print axioms same_coherent
#print axioms natural
end Models

end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four
