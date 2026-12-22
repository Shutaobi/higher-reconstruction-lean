import HigherReconstruction.HHBarCharResidualClean
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I}
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
variable {F : P k I} {n : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
variable {T : Finset I}
open FormalCoordinateErasure FormalSeriesPartial

open DiagonalRegularCoefficients
namespace Axis

variable {S U : Finset I} {i : I} {x y : ordinary k I} {p q : ℤ}

namespace Residual
open Hyper
variable {a r s t : I}
set_option linter.unusedSectionVars false

open ExteriorCoordinates

variable {g : I → Option I}

theorem dc (g : I → Option I) (b : I → P k I) (i : I) (x : ordinary k I) :
    delta (D b) (adj k g i x) = -adj k g i (delta (D b) x) :=
  Car.anticomm (row k I) (LinearMap.proj i) (column b) (jet k (g i)) x

theorem adj_sq (g : I → Option I) (i : I) (z : ordinary k I) :
    adj k g i (adj k g i z) = 0 := by rw [adj,letter,delta_sq]

theorem dsq (b : I → P k I) (z : ordinary k I) :
    delta (D b) (delta (D b) z)=0 := by rw [D_eq,delta_sq]

namespace Polarized
variable (A : Polarized g T b)
include A

theorem preserves (hx : x ∈ clean k g T n) :
    delta (D b) x ∈ clean k g T (n+1) := by
  refine ⟨DiagonalOrdinary.delta_wt b hx.1,?_⟩
  intro i hi
  obtain ⟨c,w⟩ := hx.2 i hi
  have h := dc g b i x
  rw [c,map_zero,zero_eq_neg] at h
  exact ⟨h,A.stable hi x w c⟩

set_option maxHeartbeats 1500000 in
def data (A : Polarized g T b) (hi : i ∈ T) : Strip.Axis (ordinary k I) where
  x := (LinearMap.lsmul (Target k I) (ordinary k I) (coord k i)).toAddMonoidHom
  N := 0
  σ := (wipe k i).toAddMonoidHom
  reg := coord_reg i
  kill z := show wipe k i (coord k i • z) = 0 by
    rw [wipe,change_smul,eraseL_coord,if_pos rfl,zero_smul]
  comm _ := show coord k i • (0 : ordinary k I) = 0 from smul_zero _
  const z _ := map_zero (wipe k i)
  nil := ⟨1,fun _ => rfl⟩
  c := (adj k g i).toAddMonoidHom
  a := (LinearMap.mulLeft (Target k I) (rise k i)).toAddMonoidHom
  d := (delta (D b)).toAddMonoidHom
  cc z := adj_sq g i z
  ca z := by simpa only [if_pos rfl] using (adj_rise (k:=k) g i i z)
  dd := dsq b
  dc := Residual.dc g b i
  da z := by
    change delta (D b) (rise k i * z) = coord k i • z + 0 - rise k i * delta (D b) z
    rw [D_eq,rise,Car.remove,row_axis,add_zero]
  stable := A.stable hi
  cx z := map_smul (adj k g i) (coord k i) z
  cσ z := (wipe_adj g i i z).symm

theorem strip_one (hi : i ∈ T) (hn : i ∉ S)
    {x : ordinary k I} (hx : x ∈ clean k g S n)
    (hd : delta (D b) x ∈ clean k g (insert i S) (n+1)) :
    ∃ v ∈ clean k g ∅ (n-1), x - delta (D b) v ∈ clean k g (insert i S) n := by
  obtain ⟨hc,hf⟩ := hd.2 i (Finset.mem_insert_self _ _)
  obtain ⟨v,hv,r,hr,cr,sr,e⟩ := (A.data hi).strip (clean k g S n) (clean k g S (n-1))
      (fun _ _ => (clean k g S n).zero_mem)
      (fun _ hz => ⟨clean_wipe i hz,wipe_idem i _⟩)
      (fun _ hz => clean_division hn hz)
      (fun _ hz => clean_rise hn hz)
      (fun _ hz => by simpa only [add_sub_cancel_right] using clean_rise hn (clean_adj i hz))
      _ hx hc hf
  refine ⟨v,clean_mono (Finset.empty_subset S) hv,?_⟩
  rw [show x - delta (D b) v = r from e,clean_insert]
  exact ⟨hr,cr,sr⟩

theorem normal (x : ordinary k I) (hx : wt n x)
    (hd : delta (D b) x ∈ clean k g T (n+1)) :
    ∃ v, wt (n-1) v ∧ x - delta (D b) v ∈ clean k g T n := by
  obtain ⟨v,hv,e⟩ := Strip.reduce (T:=T) (delta (D b)).toAddMonoidHom
    (dsq b)
    (fun S => clean k g S n) (clean k g ∅ (n-1)) (fun S z => z ∈ clean k g S (n+1))
    (fun _ h _ hz => clean_mono h hz)
    (fun _ _ hi hn _ _ hz => A.strip_one hi hn hz)
    x ⟨hx,by simp⟩ hd
  exact ⟨v,hv.1,e⟩

#print axioms data
#print axioms normal
end Polarized
def space (k : Type*) [Field k] (g : I → Option I) (S : Finset I) (n : ℤ) : Submodule k (ordinary k I) where
  __ := clean k g S n
  smul_mem' := by
    intro t x hx
    have h : x ∈ clean k g S n := hx
    refine ⟨?_,?_⟩
    · rw [coeff_smul]
      simpa only [zero_add] using degree.scalar (parameter_wt t) h.1
    · intro i hi
      obtain ⟨c,w⟩ := h.2 i hi
      exact ⟨by rw [coeff_smul,map_smul,c,smul_zero],by rw [wipe_smul,w]⟩


theorem clean_one (g : I → Option I) (T : Finset I) : (1 : ordinary k I) ∈ clean k g T 0 := by
  refine ⟨(unitB (k:=k) (I:=I) 0).property,?_⟩
  intro i _
  exact ⟨by rw [adj,delta_apply,map_one,mul_one,one_mul,sub_self],map_one _⟩

namespace Polarized
variable (A : Polarized g T b)
abbrev complex :=
  Strata.chain (overK (delta (D b)))
    (fun x => delta_sq (row k I) (column b) x)
    (space k g T) (fun _ _ hx => A.preserves hx)

def times (g : I → Option I) (T : Finset I) (e : p+q=n) : space k g T p →ₗ[k] space k g T q →ₗ[k] space k g T n where
  toFun x := {
    toFun y := ⟨x.val*y.val,e ▸ clean_mul (m:=q) (n:=p) (S:=T) x.property y.property⟩
    map_add' y z := Subtype.ext (mul_add x.val y.val z.val)
    map_smul' a y := Subtype.ext (mul_smul_comm (parameter I a) x.val y.val) }
  map_add' x y := LinearMap.ext fun z => Subtype.ext (add_mul x.val y.val z.val)
  map_smul' a x := LinearMap.ext fun z =>
    Subtype.ext (smul_mul_assoc (parameter I a) x.val z.val)

def algebra : DiagonalDGA.Algebra.{u,max u v} k where
  c := complex A
  u := ⟨1,clean_one g _⟩
  m := times g T
  du := Subtype.ext (by
    change delta (D b) 1 = 0
    rw [delta_apply,map_one,one_mul,mul_one,sub_self])
  unit x := ⟨Subtype.ext (one_mul x.val),Subtype.ext (mul_one x.val)⟩
  assoc _ _ x y z := Subtype.ext (mul_assoc x.val y.val z.val)
  leibniz {p q n} e x y := by
    apply Subtype.ext
    change delta (D b) (x.val*y.val) = _
    rw [delta_mul,parity_twist p x.val x.property.1]
    unfold DiagonalWeights.twist
    split <;> rfl

def incl : Morphism (RingHom.id k) (algebra A) (ordinaryAlgebra b) where
  f := {
    app _ := {
      toFun x := ⟨x.val,x.property.1⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    comm _ _ := rfl }
  one := rfl
  mul _ _ _ := rfl

theorem incl_inj (p : ℤ) : Function.Injective ((incl A).f.app p) := by
  intro x y e
  exact Subtype.ext (congrArg (fun z : (ordinaryK b).X p => z.val) e)

set_option maxHeartbeats 2000000 in
theorem incl_quasi : Quasi (incl A).f := by
  constructor
  · intro m x hx
    have hd : delta (D b) x.val = 0 := congrArg Subtype.val hx
    obtain ⟨u,hu,q⟩ := A.normal _ x.property
      (by rw [hd]; exact (clean k g T _).zero_mem)
    rw [add_sub_cancel_right] at hu
    refine ⟨⟨_,q⟩,Subtype.ext ?_,⟨u,hu⟩,Subtype.ext (sub_add_cancel _ _)⟩
    change delta (D b) (x.val - delta (D b) u) = 0
    rw [map_sub,hd,D_eq,delta_sq,sub_zero]
  · rintro m x _ ⟨z,hz⟩
    have hd : delta (D b) z.val = x.val := congrArg Subtype.val hz
    obtain ⟨u,_,q⟩ := A.normal _ z.property (by rw [hd]; exact x.property)
    refine ⟨⟨_,q⟩,Subtype.ext ?_⟩
    change delta (D b) (z.val - delta (D b) u) = x.val
    rw [map_sub,hd,D_eq,delta_sq,sub_zero]


#print axioms algebra
#print axioms incl_quasi
end Polarized


end Residual
end Axis
end HigherReconstruction.Characteristic.K
