import HigherReconstruction.DiagonalGraphJet
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
universe z
variable {J : Type z}


namespace Hoch
universe r s t
variable {T : Type s} {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T}


/-- The pieces of Hochschild cohomology used in the calculation:
graded vector spaces with Gerstenhaber bracket (shifted degree zero)
and the cup unit. This record encodes operations only. -/
structure Values (k : Type u) [Field k] where
  X : ℤ → Type r
  [add : ∀ p, AddCommGroup (X p)]
  [mod : ∀ p, Module k (X p)]
  one : X (-1)
  bracket : ∀ p q, X p → X q → X (p+q)

attribute [instance] Values.add Values.mod
variable {U : Values.{u,r} k} {V : Values.{u,s} k} {W : Values.{u,t} k}

structure Transfer (U : Values.{u,r} k) (V : Values.{u,s} k) where
  run : ∀ p, U.X p →ₗ[k] V.X p
  one : run (-1) U.one = V.one
  bracket : ∀ p q x y, run (p+q) (U.bracket p q x y) =
    V.bracket p q (run p x) (run q y)

namespace Transfer

def Bij (f : Transfer U V) : Prop := ∀ p, Function.Bijective (f.run p)

def thenMap (f : Transfer U V) (g : Transfer V W) : Transfer U W where
  run p := (g.run p).comp (f.run p)
  one := by rw [LinearMap.comp_apply,f.one,g.one]
  bracket p q x y := by simp only [LinearMap.comp_apply,f.bracket,g.bracket]

theorem bij_comp {f : Transfer U V} {g : Transfer V W} (hf : f.Bij) (hg : g.Bij) :
    (f.thenMap g).Bij := fun p => (hg p).comp (hf p)

def equiv (f : Transfer U V) (h : f.Bij) (p : ℤ) : U.X p ≃ₗ[k] V.X p :=
  LinearEquiv.ofBijective (f.run p) (h p)

def inv (f : Transfer U V) (h : f.Bij) : Transfer V U where
  run p := (f.equiv h p).symm.toLinearMap
  one := (f.equiv h (-1)).symm_apply_eq.mpr f.one.symm
  bracket p q x y := by
    apply (f.equiv h (p+q)).injective
    simp only [LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
    change _ = f.run (p+q) _
    rw [f.bracket]
    exact congrArg₂ (V.bracket p q)
      ((f.equiv h p).apply_symm_apply x).symm ((f.equiv h q).apply_symm_apply y).symm

theorem inv_bij (f : Transfer U V) (h : f.Bij) : (f.inv h).Bij :=
  fun p => (f.equiv h p).symm.bijective

theorem after_inv (f : Transfer U V) (h : f.Bij) (x : V.X i) :
    f.run i ((f.inv h).run i x) = x := (f.equiv h i).apply_symm_apply x

theorem inv_after (f : Transfer U V) (h : f.Bij) (x : U.X i) :
    (f.inv h).run i (f.run i x) = x := (f.equiv h i).symm_apply_apply x

#print axioms inv
#print axioms bij_comp
end Transfer
end Hoch
end HigherReconstruction.PointRecovery.Morita
end
