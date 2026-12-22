import HigherReconstruction.DiagonalWalkNativeHochTensorEquiv31
import HigherReconstruction.DiagonalWalkActualCycles31

/-! The ordinary homogeneous tensor product presentation is linearly
isomorphic to the actual Hochschild complex in every degree.
The same actual differential is carried to the same full product,
with literal input evaluation on pure tuples. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalTower
universe u v w
variable {k : Type u} [Field k] {S : Type w}
variable {L : Table.{u,max u v,w} k S}
variable {x y : S}
set_option maxHeartbeats 1520000
set_option synthInstance.maxHeartbeats 160000

def nativeHochActualTermsEquiv31 (L : Table.{u,max u v,w} k S) (r : ℤ) :
    multilinearTerms31 L r ≃ {f : TermsAt L r // Multilinear f} where
  toFun f := ⟨rawCoeff31 f.val,f.property⟩
  invFun f := ⟨rawOfTerms31 f.val,rawOfTerms_multilinear31 f.val f.property⟩
  left_inv f := Subtype.ext (rawOfTerms_rawCoeff31 f.val)
  right_inv f := Subtype.ext (rawCoeff_rawOfTerms31 f.val)

def nativeHochActualTensorEquiv31 (L : Table.{u,max u v,w} k S) (r : ℤ) :
    multilinearTerms31 L r ≃ NativeHochTensorCochains31 L r :=
  (nativeHochActualTermsEquiv31 L r).trans (nativeHochTensorEquiv31 L r)

theorem nativeHochActualTensor_read31 (r : ℤ) (f : multilinearTerms31 L r)
    (t : NativeHochShape31 S x y) (a : nativeHochTuple31 L t) :
    nativeHochActualTensorEquiv31 L r f x y t (nativeHochPureTensor31 t a)=
      rawCoeff31 f.val (nativeHochFill31 L t a) (by rw [nativeHochFill_deg31]) :=
  nativeHochTensor_ofTerms_read31 (rawCoeff31 f.val) f.property t a

def nativeHochActualTensorLinear31 (L : Table.{u,max u v,w} k S) (r : ℤ) :
    multilinearTerms31 L r ≃ₗ[k] NativeHochTensorCochains31 L r where
  toEquiv := nativeHochActualTensorEquiv31 L r
  map_add' f g := by
    funext x y t
    apply nativeHochTensor_ext31 t
    intro a
    let w := nativeHochFill31 L t a
    have e : w.deg+r=nativeHochDeg31 t+r := congrArg (·+r) (nativeHochFill_deg31 t a)
    calc
      _ = rawCoeff31 (f+g).val w e := nativeHochActualTensor_read31 r (f+g) t a
      _ = rawCoeff31 f.val w e+rawCoeff31 g.val w e := map_add (rawCoeffEval31 w e) f.val g.val
      _ = _ := congrArg₂ (·+·) (nativeHochActualTensor_read31 r f t a).symm
        (nativeHochActualTensor_read31 r g t a).symm
  map_smul' c f := by
    funext x y t
    apply nativeHochTensor_ext31 t
    intro a
    let w := nativeHochFill31 L t a
    have e : w.deg+r=nativeHochDeg31 t+r := congrArg (·+r) (nativeHochFill_deg31 t a)
    calc
      _ = rawCoeff31 (c • f).val w e := nativeHochActualTensor_read31 r (c • f) t a
      _ = c • rawCoeff31 f.val w e := map_smul (rawCoeffEval31 w e) c f.val
      _ = _ := congrArg (c • ·) (nativeHochActualTensor_read31 r f t a).symm

def nativeHochActualTensorCochain31 (L : Table.{u,max u v,w} k S) :
    Cochain.{u,max u v w} k where
  X r := NativeHochTensorCochains31 L r
  d r := (nativeHochActualTensorLinear31 L (r+1)).toLinearMap.comp
    (((actualWalkHochschild31 L).d r).comp (nativeHochActualTensorLinear31 L r).symm.toLinearMap)
  dd r x := by
    let E := nativeHochActualTensorLinear31 L r
    let F := nativeHochActualTensorLinear31 L (r+1)
    let G := nativeHochActualTensorLinear31 L ((r+1)+1)
    change G ((actualWalkHochschild31 L).d (r+1)
      (F.symm (F ((actualWalkHochschild31 L).d r (E.symm x)))))=0
    rw [F.symm_apply_apply,(actualWalkHochschild31 L).dd,map_zero]

theorem nativeHochActualTensor_comm31 (r : ℤ) (f : multilinearTerms31 L r) :
    (nativeHochActualTensorCochain31 L).d r (nativeHochActualTensorLinear31 L r f)=
      nativeHochActualTensorLinear31 L (r+1) ((actualWalkHochschild31 L).d r f) := by
  change nativeHochActualTensorLinear31 L (r+1) ((actualWalkHochschild31 L).d r
    ((nativeHochActualTensorLinear31 L r).symm (nativeHochActualTensorLinear31 L r f)))=_
  rw [LinearEquiv.symm_apply_apply]

#print axioms nativeHochActualTensor_read31
#print axioms nativeHochActualTensorLinear31
#print axioms nativeHochActualTensorCochain31
#print axioms nativeHochActualTensor_comm31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
