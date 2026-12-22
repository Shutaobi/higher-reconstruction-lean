import HigherReconstruction.DiagonalBiactionRespects
import HigherReconstruction.DiagonalClassCompose

/-! # Closed cochains and degree-zero augmentations into the restricted diagonal -/
namespace HigherReconstruction.DiagonalOrdinary
noncomputable section
open DiagonalRight DiagonalTower DiagonalTensor DiagonalDGA DiagonalWeights
open FormalDiagonalHessian
open scoped Classical
universe u v w
variable {k : Type u} [Field k] {I : Type v} [Fintype I] {p q n t : ℤ}
namespace Biaction
variable {A : DiagonalDGA.Algebra.{u,max u v} k} {D : Cochain.{u,max u v} k} (M : Biaction A D)

open DiagonalMixed DiagonalEnriched
variable {b : I → P k I} {F : P k I}
    (α : Morphism (RingHom.id k) A (ordinaryAlgebra b))
    (hi : ∀ n, Function.Injective (α.f.app n))

open DiagonalClasses
namespace Coeval
variable {M : Biaction A D} {α : Morphism (RingHom.id k) A (ordinaryAlgebra b)}
  [CharZero k] (z : Coeval M α n) (hb : Splits F b)
  (hi : ∀ n, Function.Injective (α.f.app n))

def asMap : (maps (M.asModule α hi) ((envelopeInclusion α hi).res (diagonalModule hb))).X n :=
  ⟨z.asFamily hb hi,z.respects hb hi⟩

def asCycle : cycles (maps (M.asModule α hi)
    ((envelopeInclusion α hi).res (diagonalModule hb))) n := by
  refine ⟨z.asMap hb hi,?_⟩
  change (maps _ _).d n (z.asMap hb hi) = 0
  apply graded_ext
  intro X q s e v
  obtain ⟨rfl⟩ : n+q+1=s := by omega
  rw [maps_d _ _ (rfl : n+q=n+q)]
  exact sub_eq_zero.mpr (z.closed rfl v)

theorem asCycle_app (e : n+q=t) (v : D.X q) :
    (z.asCycle hb hi).val.val () q t ⟨e⟩ v = z.app e v := rfl

variable (a : Coeval M α 0)
def asNatural : Natural (M.asModule α hi) ((envelopeInclusion α hi).res (diagonalModule hb)) where
  atObj X := {
    app q := a.asFamily hb hi X q q ⟨zero_add q⟩
    comm q v := a.closed (zero_add q) v }
  natural {X Y} q _ t e g v :=
    a.respects hb hi (X := X) (Y := Y) e (zero_add q) (zero_add t) e g v

theorem asNatural_app (v : D.X q) :
    ((a.asNatural hb hi).atObj ()).app q v = a.app (zero_add q) v := rfl

#print axioms asCycle
#print axioms asNatural
#check @asCycle
#check @asNatural
end Coeval
end Biaction
end
end HigherReconstruction.DiagonalOrdinary
