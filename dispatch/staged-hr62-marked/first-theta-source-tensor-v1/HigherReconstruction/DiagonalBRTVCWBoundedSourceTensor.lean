import HigherReconstruction.DiagonalBRTVBoundedHomUnit
import HigherReconstruction.DiagonalBRTVSYStalkRep

/-! The literal tensor source used by the internal differential in
Chen--Wang §7.1 at every arity. Degrees here are the original input
degrees of A; the suspension sign belongs to the total Hom commutator.
No finite-dimensional-over-k hypothesis is imposed. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSourceTensor
open scoped TensorProduct
open DiagonalTower (Cochain Chain)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

/-- The true arity-p source differential, with all letters unchanged. -/
def sourceD (A : BoundedCoh R) (p : ℕ) (i : ℤ) :
    stage k (A.term i) p →ₗ[k] stage k (A.term (i+1)) p :=
  atStage k p (A.cochain.d i)

theorem sourceD_sq (A : BoundedCoh R) (p : ℕ) (i : ℤ) (x : stage k (A.term i) p) :
    sourceD k A p (i+1) (sourceD k A p i x) = 0 := by
  have hc : (A.cochain.d (i+1)).comp (A.cochain.d i) = 0 :=
    LinearMap.ext fun y => A.cochain.dd i y
  calc
    _ = atStage k (M:=A.term i) (N:=A.term ((i+1)+1)) p
        ((A.cochain.d (i+1)).comp (A.cochain.d i)) x :=
      (LinearMap.congr_fun (atStage_comp k (M:=A.term i) (N:=A.term (i+1))
        (T:=A.term ((i+1)+1)) p (A.cochain.d i) (A.cochain.d (i+1))) x).symm
    _ = _ := by rw [hc, map_zero, LinearMap.zero_apply]

/-- This source cochain is honest even when the individual terms have
infinite k-dimension: only coherence over R was given. -/
def source (A : BoundedCoh R) (p : ℕ) : Cochain.{u,u} k where
  X i := stage k (A.term i) p
  d := sourceD k A p
  dd := sourceD_sq k A p

theorem sourceD_prepend (A : BoundedCoh R) (p : ℕ) (i : ℤ)
    (a : Reduced k R) (x : stage k (A.term i) p) :
    sourceD k A (p+1) i (a ⊗ₜ[k] x) = a ⊗ₜ[k] sourceD k A p i x := rfl

/-- Functoriality of the literal tensor-source assignment on native
chain maps, with no abstract substitute for the source complex. -/
def sourceChain (p : ℕ) (f : Chain A.cochain B.cochain) :
    Chain (source k A p) (source k B p) where
  app i := atStage k p (f.app i)
  comm i x := by
    have hc : (B.cochain.d i).comp (f.app i) = (f.app (i+1)).comp (A.cochain.d i) :=
      LinearMap.ext fun y => f.comm i y
    calc
      _ = atStage k (M:=A.term i) (N:=B.term (i+1)) p
          ((B.cochain.d i).comp (f.app i)) x :=
        (LinearMap.congr_fun (atStage_comp k (M:=A.term i) (N:=B.term i)
          (T:=B.term (i+1)) p (f.app i) (B.cochain.d i)) x).symm
      _ = atStage k (M:=A.term i) (N:=B.term (i+1)) p
          ((f.app (i+1)).comp (A.cochain.d i)) x :=
        congrArg (fun g => atStage k (M:=A.term i) (N:=B.term (i+1)) p g x) hc
      _ = _ := LinearMap.congr_fun (atStage_comp k (M:=A.term i) (N:=A.term (i+1))
        (T:=B.term (i+1)) p (A.cochain.d i) (f.app (i+1))) x

theorem sourceChain_comp_app (p : ℕ) (f : Chain A.cochain B.cochain)
    (g : Chain B.cochain C.cochain) (i : ℤ) :
    (sourceChain k (A:=A) (B:=C) p (Chain.comp g f)).app i =
      ((sourceChain k (A:=B) (B:=C) p g).app i).comp ((sourceChain k (A:=A) (B:=B) p f).app i) :=
  atStage_comp k (M:=A.term i) (N:=B.term i) (T:=C.term i) p (f.app i) (g.app i)

theorem sourceChain_id_app (A : BoundedCoh R) (p : ℕ) (i : ℤ) :
    (sourceChain k (A:=A) (B:=A) p (Chain.id A.cochain)).app i = LinearMap.id :=
  atStage_id k (M:=A.term i) p

#print axioms sourceD_sq
#print axioms sourceD_prepend
#print axioms sourceChain
#print axioms sourceChain_comp_app
#print axioms sourceChain_id_app
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSourceTensor
end
