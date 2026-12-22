import HigherReconstruction.HHBarCharBiLengthComplexes
import HigherReconstruction.HHBarCharBiModule
import HigherReconstruction.DiagonalBiactionModule

/-! The original graded module action on the exact length quotient.
The length splitting is used to read the action, not to split d. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open DiagonalTower DiagonalDGA DiagonalTensor DiagonalRight DiagonalOrdinary
  DiagonalWeights FormalDiagonalHessian

universe u v
variable {k : Type u} {A I : Type v} [Field k] [Fintype I] {g : A → ℤ}
variable {D : RawDG k g} {B : DiagonalDGA.Algebra.{u,max u v} k}

section Projections
variable (D)

def actualTopLengthIncl (n : ℕ) (q : ℤ) :
    (actualTopLengthComplex D n).X q →ₗ[k] (bar D).X q :=
  LinearMap.codRestrict (piece k g q) (actualTopLengthPiece k g n q).subtype
    (fun z => ⟨supported_imp (P:=fun w : List A => w.length=n+2) z.property.1
      (by intro w h; omega),z.property.2⟩)

def actualTopLengthRead (n : ℕ) (q : ℤ) :
    (bar D).X q →ₗ[k] (actualTopLengthComplex D n).X q :=
  LinearMap.codRestrict (actualTopLengthPiece k g n q)
    ((lengthPick (n+2)).comp (piece k g q).subtype)
    (fun z => ⟨lengthPick_supported (n+2) z.val,
      (lengthPick_preservesPiece (n+2) z.property).2⟩)

theorem actualTopLengthRead_incl (n : ℕ) (q : ℤ) (z : (actualTopLengthComplex D n).X q) :
    actualTopLengthRead D n q (actualTopLengthIncl D n q z) = z :=
  Subtype.ext (lengthPick_fixed z.property.1)

private theorem actualTopLengthIncl_injective (n : ℕ) (q : ℤ) :
    Function.Injective (actualTopLengthIncl D n q) :=
  fun _ _ h => Subtype.ext (congrArg Subtype.val h)
end Projections

variable (F : Frame D B) {b : I → P k I}
variable (α : Morphism (RingHom.id k) B (ordinaryAlgebra b))
variable (hi : ∀ q, Function.Injective (α.f.app q))

private abbrev oldFrameEnv := F.bi.asModule α hi

private theorem actualTopRead_act_pure (n : ℕ) {q r t : ℤ} (e : q+r=t)
    (i : Place r) (x : B.c.X i.p) (y : B.c.X i.q) (z : (bar D).X q) :
    actualTopLengthIncl D n t (actualTopLengthRead D n t
      ((oldFrameEnv F α hi).act (X:=()) (Y:=()) q r t e (DiagonalTensor.pure B.c B.c i x y) z)) =
    (oldFrameEnv F α hi).act (X:=()) (Y:=()) q r t e (DiagonalTensor.pure B.c B.c i x y)
      (actualTopLengthIncl D n q (actualTopLengthRead D n q z)) := by
  apply Subtype.ext
  change lengthPick (n+2) ((oldFrameEnv F α hi).act (X:=()) (Y:=()) q r t e
    (DiagonalTensor.pure B.c B.c i x y) z).val =
    ((oldFrameEnv F α hi).act (X:=()) (Y:=()) q r t e (DiagonalTensor.pure B.c B.c i x y)
      (actualTopLengthIncl D n q (actualTopLengthRead D n q z))).val
  rw [Biaction.pure_action,Biaction.pure_action]
  simp only [twist_as_sign]
  change lengthPick (n+2) (koszulSign k (i.q*(q+i.p)) •
    left D (F.encode i.q y) (right D (θ g 1 (F.encode i.p x)) z.val)) =
    koszulSign k (i.q*(q+i.p)) •
      left D (F.encode i.q y) (right D (θ g 1 (F.encode i.p x)) (lengthPick (n+2) z.val))
  have hR : right D (θ g 1 (F.encode i.p x)) z.val ∈ AtLeast k A 2 :=
    (F.r rfl z x).property.1
  rw [map_smul,lengthPick_leftAction D n _ hR,lengthPick_rightAction D n _ z.property.1]

theorem actualTopRead_act (n : ℕ) {q r t : ℤ} (e : q+r=t)
    (v : (total B.c B.c).X r) (z : (bar D).X q) :
    actualTopLengthIncl D n t (actualTopLengthRead D n t
      ((oldFrameEnv F α hi).act (X:=()) (Y:=()) q r t e v z)) =
    (oldFrameEnv F α hi).act (X:=()) (Y:=()) q r t e v
      (actualTopLengthIncl D n q (actualTopLengthRead D n q z)) := by
  induction v using induction_space B.c B.c with
  | zero => simp only [map_zero,LinearMap.zero_apply]
  | add x y hx hy => simp only [map_add,LinearMap.add_apply,hx,hy]
  | basic i x y => exact actualTopRead_act_pure F α hi n e i x y z

def actualTopEnvelopeAct (n : ℕ) {q r t : ℤ} (e : q+r=t) :
    (total B.c B.c).X r →ₗ[k]
      (actualTopLengthComplex D n).X q →ₗ[k] (actualTopLengthComplex D n).X t where
  toFun v := (actualTopLengthRead D n t).comp
    (((oldFrameEnv F α hi).act (X:=()) (Y:=()) q r t e v).comp (actualTopLengthIncl D n q))
  map_add' v w := by
    apply LinearMap.ext
    intro z
    simp only [LinearMap.comp_apply,map_add,LinearMap.add_apply]
  map_smul' c v := by
    apply LinearMap.ext
    intro z
    simp only [LinearMap.comp_apply,map_smul,LinearMap.smul_apply]

theorem actualTopEnvelopeAct_incl (n : ℕ) {q r t : ℤ} (e : q+r=t)
    (v : (total B.c B.c).X r) (z : (actualTopLengthComplex D n).X q) :
    actualTopLengthIncl D n t (actualTopEnvelopeAct F α hi n e v z) =
      (oldFrameEnv F α hi).act (X:=()) (Y:=()) q r t e v (actualTopLengthIncl D n q z) := by
  change actualTopLengthIncl D n t (actualTopLengthRead D n t
    ((oldFrameEnv F α hi).act (X:=()) (Y:=()) q r t e v (actualTopLengthIncl D n q z))) = _
  rw [actualTopRead_act,actualTopLengthRead_incl]

theorem actualTopEnvelopeAct_product (n : ℕ) {q r s : ℤ}
    (z : (actualTopLengthComplex D n).X q) (v : (total B.c B.c).X r)
    (w : (total B.c B.c).X s) :
    actualTopEnvelopeAct F α hi n rfl w (actualTopEnvelopeAct F α hi n rfl v z) =
      actualTopEnvelopeAct F α hi n (add_assoc q r s).symm ((enveloped α hi).m rfl v w) z := by
  apply actualTopLengthIncl_injective D n (q+r+s)
  simp only [actualTopEnvelopeAct_incl]
  exact (oldFrameEnv F α hi).assoc (X:=()) (Y:=()) (Z:=()) q r s (actualTopLengthIncl D n q z) v w

#print axioms actualTopRead_act
#print axioms actualTopEnvelopeAct_incl
#print axioms actualTopEnvelopeAct_product
end HigherReconstruction.Characteristic.DiagonalBar
