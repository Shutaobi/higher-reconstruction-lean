import HigherReconstruction.OGAmbient

/-!
# Actual algebra homomorphisms on the finite-degree carrier

Each edge carries a unital AlgHom commuting with d and the grading;
ordinary cohomology bijectivity is transferred using cone exactness.
-/
noncomputable section
namespace HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open scoped TensorProduct Classical
universe u
variable {k : Type u} [Field k] {V W X Y : Type u}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  {A : Discrete k V} {B : Discrete k W} {C : Discrete k X}

namespace Ordinary
variable {G : Grading k V} {H : Grading k W}


namespace DG
structure Map (S T : DG k) where
  alg : S.T →ₐ[k] T.T
  degree : ∀ {i x}, x ∈ S.gr.C i → alg x ∈ T.gr.C i
  comm : ∀ x, alg (S.gr.d x) = T.gr.d (alg x)

variable {S T U : DG k}

def Map.chain (f : Map S T) : Chain S.gr T.gr :=
  ⟨f.alg.toLinearMap,fun h => f.degree h,f.comm⟩

structure Arrow (S T : DG k) extends Map S T where
  quasi : QuasiIso toMap.chain

inductive Zigzag : DG k → DG k → Type (u+1) where
  | nil (S : DG k) : Zigzag S S
  | fwd {S T U} : Zigzag S T → Arrow T U → Zigzag S U
  | bwd {S T U} : Zigzag S T → Arrow U T → Zigzag S U

def Zigzag.concat (p : Zigzag S T) : {U : DG k} → Zigzag T U → Zigzag S U
  | _,.nil _ => p
  | _,.fwd q f => .fwd (p.concat q) f
  | _,.bwd q f => .bwd (p.concat q) f

def Zigzag.symm : {S T : DG k} → Zigzag S T → Zigzag T S
  | _,_,.nil S => .nil S
  | _,T,.fwd q f => (Zigzag.bwd (.nil T) f).concat q.symm
  | _,T,.bwd q f => (Zigzag.fwd (.nil T) f).concat q.symm

def Arrow.equiv (f : Arrow S T) (i : ℤ) :
    (whole S.gr).H i ≃ₗ[k] (whole T.gr).H i :=
  LinearEquiv.ofBijective ((wholeMap f.toMap.chain).onH i) (f.quasi i)

def Zigzag.equiv : {S T : DG k} → Zigzag S T → (i : ℤ) →
    (whole S.gr).H i ≃ₗ[k] (whole T.gr).H i
  | _,_,.nil _,_ => LinearEquiv.refl _ _
  | _,_,.fwd p f,i => (p.equiv i).trans (f.equiv i)
  | _,_,.bwd p f,i => (p.equiv i).trans (f.equiv i).symm

#print axioms Zigzag.equiv
end DG

namespace Ambient
variable (R : Ambient G) (S : Ambient H) (F : Chain G H)

def ordinaryMap (h1 : F.f R.unit = S.unit)
    (hm : ∀ x y, F.f (R.mul x y) = S.mul (F.f x) (F.f y)) :
    DG.Map R.dg S.dg where
  alg := {
    toFun := (restrict F).f
    map_zero' := map_zero _
    map_add' := map_add _
    map_one' := Subtype.ext h1
    map_mul' := fun x y => Subtype.ext (hm x.val y.val)
    commutes' := by
      intro c
      change (restrict F).f (c • R.one) = c • S.one
      rw [map_smul]
      exact congrArg (c • ·) (Subtype.ext h1) }
  degree := fun h => (restrict F).graded h
  comm := (restrict F).comm

def ordinaryArrow (h1 : F.f R.unit = S.unit)
    (hm : ∀ x y, F.f (R.mul x y) = S.mul (F.f x) (F.f y)) (hq : QuasiIso F) :
    DG.Arrow R.dg S.dg where
  toMap := R.ordinaryMap S F h1 hm
  quasi := restrict_quasi F hq

#print axioms ordinaryArrow
end Ambient
end Ordinary
end HigherReconstruction.PCDual
