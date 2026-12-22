import HigherReconstruction.LYNamed
import HigherReconstruction.LCSheet
import HigherReconstruction.DiagonalKunnethProjection
import HigherReconstruction.LQProof
import HigherReconstruction.HHBarSmithProject

/-! The original full Koszul point. Keep the literal vacuum-row/period
coordinates, and all their corrected closed representatives except
for one term: the degree-zero vacuum column is the actual identity. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary DiagonalPoint
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
    DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open Characteristic.K Characteristic.K.Axis.Residual Characteristic.K.Axis.Hyper
open BarTriangular BarVariation BarCoderivation
open scoped Classical
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 4400
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I}
  (h : ∀ i, constantCoeff (b i) = 0)
local notation "U" => SideData.KoszulC b

abbrev J (I : Type) [Fintype I] := Coord I false
def vacuumColumn (I : Type) [Fintype I] : J I 0 :=
  ⟨floorIdx I,0,by rw [Side.shift_first,floorIdx,len,vacuum_weight]; decide⟩

def pi (h : ∀ i, constantCoeff (b i) = 0) (n : ℤ) :
    (U).X n →ₗ[k] (J I n → k) :=
  LinearMap.pi ((Side.frame h Side.first).ev n)

theorem pi_read (n : ℤ) (x : cycles (U) n) :
    pi h n x.val = coords h false n (cls (U) n x) := rfl

theorem pi_kill (n : ℤ) (x : (U).X n) :
    pi h (n+1) ((U).d n x) = 0 :=
  funext ((Side.frame h Side.first).annihilate n x)

theorem pi_id : pi h 0 (HExt.model b false).u = Pi.single (vacuumColumn I) (1 : k) := by
  funext i
  rw [Pi.single_apply]
  change Side.sample Side.first (1 : ordinary k I) i.i i.q = _
  rw [Side.sample,DiagonalOrdinary.coeffs,Module.End.one_apply,Module.Basis.repr_self,
    Finsupp.single_apply]
  by_cases e : i = vacuumColumn I
  · subst i
    rw [if_pos (show (vacuumColumn I).i = floorIdx I from rfl),if_pos rfl,map_one]
    change (1 : Periodic k) 0 = 1
    rw [AddMonoidAlgebra.one_def,AddMonoidAlgebra.single_apply,if_pos rfl]
  · have ni : i.i ≠ floorIdx I := fun c => e (Side.Address.ext c)
    rw [if_neg e]
    split
    · rename_i hm
      exact (ni hm).elim
    · exact congrArg (fun a : Periodic k => a i.q) (map_zero (origin k I))

def term (h : ∀ i, constantCoeff (b i) = 0) (n : ℤ) (j : J I n) : (U).X n :=
  if e : n = 0 ∧ j.i = floorIdx I then
    e.1.symm ▸ (HExt.model b false).u
  else (Side.representatives h Side.first).term n j

theorem unit_term : term h 0 (vacuumColumn I) = (HExt.model b false).u := by
  rw [term,dif_pos (by exact ⟨rfl,rfl⟩)]

theorem untouched (n : ℤ) (j : J I n) (u : ¬(n = 0 ∧ j.i = floorIdx I)) :
    term h n j = (Side.representatives h Side.first).term n j := by
  rw [term,dif_neg u]

theorem term_closed (n : ℤ) (j : J I n) : (U).d n (term h n j) = 0 := by
  by_cases e : n = 0 ∧ j.i = floorIdx I
  · obtain ⟨rfl,hj⟩ := e
    have et : j = vacuumColumn I := Side.Address.ext hj
    rw [et,unit_term]
    exact (HExt.model b false).du
  · rw [untouched h n j e]
    exact (Side.representatives h Side.first).closed n j

theorem pi_term (n : ℤ) (j : J I n) :
    pi h n (term h n j) = Pi.single j (1 : k) := by
  by_cases e : n = 0 ∧ j.i = floorIdx I
  · obtain ⟨rfl,hj⟩ := e
    have et : j = vacuumColumn I := Side.Address.ext hj
    rw [et,unit_term,pi_id]
  · rw [untouched h n j e]
    funext i
    rw [Pi.single_apply]
    exact Side.frame_match h Side.first n i j

def iota (h : ∀ i, constantCoeff (b i) = 0) (n : ℤ) : (J I n → k) →ₗ[k] (U).X n :=
  family (term h n)

theorem iota_at (n : ℤ) (x : J I n → k) :
    iota h n x = ∑ j, x j • term h n j := rfl

theorem iota_one (n : ℤ) (j : J I n) : iota h n (Pi.single j 1) = term h n j := by
  rw [iota_at]
  simp [Pi.single_apply,ite_smul]

theorem iota_id : iota h 0 (Pi.single (vacuumColumn I) 1) = (HExt.model b false).u := by
  rw [iota_one,unit_term]

theorem iota_closed (n : ℤ) (x : J I n → k) : (U).d n (iota h n x) = 0 := by
  simp [iota_at,term_closed]

theorem pi_iota (n : ℤ) (x : J I n → k) : pi h n (iota h n x) = x := by
  rw [iota_at,map_sum]
  simp only [map_smul,pi_term]
  funext i
  simp [Pi.single_apply]

def sec (h : ∀ i, constantCoeff (b i) = 0) (n : ℤ) :
    (J I n → k) →ₗ[k] cycles (U) n :=
  (iota h n).codRestrict _ (iota_closed h n)

theorem column (n : ℤ) (j : J I n) : (sec h n (Pi.single j 1)).val = term h n j :=
  iota_one h n j

#print axioms pi_read
#print axioms pi_id
#print axioms pi_term
#print axioms iota_id
#print axioms pi_iota
#print axioms column
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end

/-! Normalized deformation of the actual full Koszul algebra onto the
corrected coordinates. The actual projection is the fixed linear sample
on all cochains, including noncycles. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary DiagonalPoint
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
    DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open Characteristic.K Characteristic.K.Axis.Residual Characteristic.K.Axis.Hyper
open BarTriangular BarVariation BarCoderivation
open scoped Classical
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 4400
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I}
  (h : ∀ i, constantCoeff (b i) = 0)
local notation "U" => SideData.KoszulC b

def t (h : ∀ i, constantCoeff (b i) = 0) (n : ℤ) : (U).X (n+1) →ₗ[k] (U).X n :=
  liftD (U) n - (iota h n).comp ((pi h n).comp (liftD (U) n))

theorem t_at (n : ℤ) (x : (U).X (n+1)) :
    t h n x = liftD (U) n x - iota h n (pi h n (liftD (U) n x)) := rfl

theorem td (n : ℤ) (x : (U).X n) :
    (U).d n (t h n ((U).d n x)) = (U).d n x := by
  rw [t_at,map_sub,iota_closed,sub_zero,d_liftD]

theorem pi_t (n : ℤ) (x : (U).X (n+1)) : pi h n (t h n x) = 0 := by
  rw [t_at,map_sub,pi_iota,sub_self]

def kappa (h : ∀ i, constantCoeff (b i) = 0) (n : ℤ) : (U).X n →ₗ[k] (U).X n :=
  LinearMap.id - (t h n).comp ((U).d n) - (iota h n).comp (pi h n)

theorem kappa_at (n : ℤ) (x : (U).X n) :
    kappa h n x = x - t h n ((U).d n x) - iota h n (pi h n x) := rfl

theorem kappa_boundary (n : ℤ) (x : (U).X (n+1)) :
    ∃ y, (U).d n y = kappa h (n+1) x := by
  apply (Side.frame h Side.first).exactAt n
  · change (U).d (n+1) (kappa h (n+1) x) = 0
    rw [kappa_at,map_sub,map_sub,td,iota_closed,sub_self,sub_zero]
  · have e : pi h (n+1) (kappa h (n+1) x) = 0 := by
      rw [kappa_at,map_sub,map_sub,pi_t,pi_iota,sub_zero,sub_self]
    exact congrFun e

def homotopy (h : ∀ i, constantCoeff (b i) = 0) (n : ℤ) : (U).X (n+1) →ₗ[k] (U).X n :=
  (t h n).comp (kappa h (n+1))

theorem hom_at (n : ℤ) (x : (U).X (n+1)) :
    homotopy h n x = t h n (kappa h (n+1) x) := rfl

theorem pi_hom (n : ℤ) (x : (U).X (n+1)) :
    pi h n (homotopy h n x) = 0 := pi_t h n _

theorem hom_iota (n : ℤ) (x : J I (n+1) → k) :
    homotopy h n (iota h (n+1) x) = 0 := by
  rw [hom_at,kappa_at,iota_closed,pi_iota,map_zero,sub_zero,sub_self,map_zero]

theorem d_hom (n : ℤ) (x : (U).X (n+1)) :
    (U).d n (homotopy h n x) = kappa h (n+1) x := by
  obtain ⟨y,e⟩ := kappa_boundary h n x
  rw [hom_at,← e,td]

theorem hom_d (n : ℤ) (x : (U).X n) :
    homotopy h n ((U).d n x) = t h n ((U).d n x) := by
  rw [hom_at,kappa_at,(U).dd,pi_kill,map_zero,map_zero,sub_zero,sub_zero]

theorem deformation (n : ℤ) (x : (U).X (n+1)) :
    (U).d n (homotopy h n x) + homotopy h (n+1) ((U).d (n+1) x) =
      x - iota h (n+1) (pi h (n+1) x) := by
  rw [d_hom,hom_d,kappa_at]
  abel

theorem hom_hom (n : ℤ) (x : (U).X (n+1+1)) :
    homotopy h n (homotopy h (n+1) x) = 0 := by
  rw [hom_at h n,kappa_at,d_hom,pi_hom,map_zero,sub_zero,hom_at,sub_self,map_zero]

def primitive (h : ∀ i, constantCoeff (b i) = 0) (n : ℤ) :
    cycles (U) (n+1) →ₗ[k] (U).X n :=
  -(homotopy h n).comp (cycles (U) (n+1)).subtype

theorem correction (n : ℤ) (x : cycles (U) (n+1)) :
    (U).d n (primitive h n x) = (sec h (n+1) (pi h (n+1) x.val)).val - x.val := by
  change (U).d n (-(homotopy h n x.val)) = iota h (n+1) (pi h (n+1) x.val) - x.val
  rw [map_neg,d_hom,kappa_at,show (U).d (n+1) x.val = 0 from x.property,
    map_zero,sub_zero,neg_sub]

/-- The signed primitive required by ChosenContraction is the negative
of our normalized homotopy, restricted to cycles. No quasi-isomorphism
or chosen projection needs to be assumed in this interface. -/
def chosen (F : Rows k I (Sigma (J I)))
    (unary : ∀ n j, into b false n (term h n j) = F [⟨n,j⟩]) :
    SideData.ChosenContraction b F where
  sec := sec h
  proj := pi h
  primitive := primitive h
  forward n j := by rw [column,unary]
  kills := pi_kill h
  retract := pi_iota h
  correction := correction h

#print axioms deformation
#print axioms pi_hom
#print axioms hom_iota
#print axioms hom_hom
#print axioms correction
#print axioms chosen
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end

/-! Application of one ordinary unital transfer theorem on the original
Koszul point, to the prescribed normalized contraction. Only its positive
Taylor arrow and the one-output equations are needed; neither its reverse,
nor the quasi-isomorphism, nor its unit column are extra inputs. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary DiagonalPoint
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
    DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open Characteristic.K Characteristic.K.Axis.Residual Characteristic.K.Axis.Hyper
open BarTriangular BarVariation BarCoderivation
open scoped Classical
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 4400
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I}
  (h : ∀ i, constantCoeff (b i) = 0)
local notation "U" => SideData.KoszulC b

open HHBarMap BarNormalizedDefect Characteristic.Unfold SelectedCells.FiniteTw

structure Retraction (a : I → P k I) where
  p : ∀ n, (SideData.KoszulC a).X n →ₗ[k] (J I n → k)
  s : ∀ n, (J I n → k) →ₗ[k] (SideData.KoszulC a).X n
  t : ∀ n, (SideData.KoszulC a).X (n+1) →ₗ[k] (SideData.KoszulC a).X n
  unit : s 0 (Pi.single (vacuumColumn I) 1) = (HExt.model a false).u
  pd : ∀ n x, p (n+1) ((SideData.KoszulC a).d n x) = 0
  ds : ∀ n x, (SideData.KoszulC a).d n (s n x) = 0
  ps : ∀ n x, p n (s n x) = x
  deforms : ∀ n x, (SideData.KoszulC a).d n (t n x) + t (n+1) ((SideData.KoszulC a).d (n+1) x) = x - s (n+1) (p (n+1) x)
  pt : ∀ n x, p n (t n x) = 0
  ts : ∀ n x, t n (s (n+1) x) = 0
  tt : ∀ n x, t n (t (n+1) x) = 0

def canonical (h : ∀ i, constantCoeff (b i) = 0) : Retraction b where
  p := pi h
  s := iota h
  t := homotopy h
  unit := iota_id h
  pd := pi_kill h
  ds := iota_closed h
  ps := pi_iota h
  deforms := deformation h
  pt := pi_hom h
  ts := hom_iota h
  tt := hom_hom h

/-- Lefèvre-Hasegawa transfer for just the given retraction. Both
coderivations have the global minus in its sign convention. The rows F
have degree zero in the suspension and are not themselves negated. -/
structure Forward (A : Retraction b) where
  m : Ops k (Sigma (J I))
  F : Rows k I (Sigma (J I))
  empty : m [] = 0
  unary : ∀ i, m [i] = 0
  deg : ∀ w i, i ∈ (m w).support → susp (J I) i = degree (susp (J I)) w + 1
  square : ∀ w, taylor (-m) (insertionBar (susp (J I)) (-m) (word w)) = 0
  f_empty : F [] = 0
  homogeneous : ∀ w, Homogeneous false (degree (susp (J I)) w + 1) (F w)
  relation : ∀ w, weigh F (insertionBar (susp (J I)) (-m) (word w)) =
      -(Square.diff b (F w) + quadratic (susp (J I)) F w)
  first : ∀ n j, into b false n (A.s n (Pi.single j 1)) = F [⟨n,j⟩]
  higher : ∀ w, ⟨0,vacuumColumn I⟩ ∈ w → 2 ≤ w.length → F w = 0

namespace Forward
variable {A : Retraction b} (t : Forward A)

theorem minimal : Minimal (susp (J I)) t.m := by
  have hm : Parity (susp (J I)) (susp (J I)) 1 t.m := by
    intro w i hi
    rw [t.deg w i hi]
  have e : (insertionBar (susp (J I)) t.m).comp (insertionBar (susp (J I)) t.m) = 0 := by
    apply (Smith.square_relative hm).detect rfl rfl
    rw [← LinearMap.comp_assoc,corestrict_insertion]
    apply HHBarMap.ext_word
    intro w
    have z := t.square w
    rw [Composable.signed_taylor,Composable.signed_insert,LinearMap.neg_apply,
      LinearMap.neg_apply,map_neg,neg_neg] at z
    exact z
  exact ⟨t.empty,t.unary,t.deg,fun w => LinearMap.congr_fun e (word w)⟩

theorem map : Taylor b false (susp (J I)) t.m t.F where
  empty := t.f_empty
  grade := t.homogeneous
  chain w := by
    have z := t.relation w
    rw [Composable.signed_insert,LinearMap.neg_apply,map_neg,neg_inj] at z
    exact z

theorem units : UnitRows (⟨0,vacuumColumn I⟩ : Sigma (J I)) t.F :=
  ⟨by rw [← t.first,A.unit,into_unit],t.higher⟩

variable (t₀ : Forward (canonical h))

theorem actual_unary (n : ℤ) (j : J I n) : into b false n (term h n j) = t₀.F [⟨n,j⟩] := by
  rw [← t₀.first]
  exact congrArg _ (iota_one h n j).symm

def record {f : P k I} (s : Splits f b) : SplitRecord b (J I) where
  f := f
  split := s
  clean := h
  m := t₀.m
  minimal := t₀.minimal
  out := t₀.F
  t := t₀.map
  D := chosen h t₀.F (actual_unary h t₀)
  u := vacuumColumn I
  unital := t₀.units

theorem entry_one (n : ℤ) : entry false t₀.F n = 1 := by
  apply Matrix.ext
  intro i j
  rw [entry,← actual_unary h t₀ n j,Matrix.one_apply]
  have e := congrFun (pi_term h n j) i
  rw [Pi.single_apply] at e
  exact e

theorem inverse_one {f : P k I} (s : Splits f b) (n : ℤ) :
    (record h t₀ s).original.inv n = 1 := by
  have e := ((record h t₀ s).full.1.inverse n).source
  change (record h t₀ s).original.inv n * entry false t₀.F n = 1 at e
  rwa [entry_one h t₀ n,Matrix.mul_one] at e

open PointRecovery.Morita

theorem value {f : P k I} (s : Splits f b) (n : ℤ) (j : J I n) :
    (record h t₀ s).value n j =
      Assemble.grade (HExt.model b false) n
        ((coords h false n).symm (Pi.single j 1)) := by
  change Assemble.grade (HExt.model b false) n
    (cls (U) n (sec h n (Pi.single j 1))) = _
  apply congrArg (Assemble.grade (HExt.model b false) n)
  apply (coords h false n).injective
  rw [LinearEquiv.apply_symm_apply,← pi_read,column,pi_term]

def atSplit {f : P k I} (d : f ∈ IsLocalRing.maximalIdeal (P k I) ^ 2)
    (s : Splits f b) (a : Forward (canonical (minimal_split s (nonlinear_origin d)))) :
    SplitRecord b (J I) :=
  record _ a s

#print axioms value
#print axioms atSplit
#print axioms minimal
#print axioms map
#print axioms units
#print axioms record
#print axioms entry_one
#print axioms inverse_one
end Forward
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end

/-! LH §1.4 p.55 takes the unsuspended contraction to satisfy iρ = 1+δH.
Only H changes sign at this point. This change is independent of
the suspended operation convention. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open DiagonalTower DiagonalTensor
universe u
variable {k : Type} [Field k] (C : Cochain.{0,0} k)
  (V : ℤ → Type) [∀ n, AddCommGroup (V n)] [∀ n, Module k (V n)]
  (s : ∀ n, V n →ₗ[k] C.X n) (p : ∀ n, C.X n →ₗ[k] V n)
  (H : ∀ n, C.X (n+1) →ₗ[k] C.X n)

structure LHSplit : Prop where
  ds : ∀ n x, C.d n (s n x) = 0
  pd : ∀ n x, p (n+1) (C.d n x) = 0
  ps : ∀ n x, p n (s n x) = x
  sp : ∀ n x, s (n+1) (p (n+1) x) = x + (C.d n (H n x) + H (n+1) (C.d (n+1) x))
  hs : ∀ n x, H n (s (n+1) x) = 0
  ph : ∀ n x, p n (H n x) = 0
  hh : ∀ n x, H n (H (n+1) x) = 0

theorem signed (ds : ∀ n x, C.d n (s n x) = 0)
    (pd : ∀ n x, p (n+1) (C.d n x) = 0)
    (ps : ∀ n x, p n (s n x) = x)
    (deforms : ∀ n x, C.d n (H n x) + H (n+1) (C.d (n+1) x) = x - s (n+1) (p (n+1) x))
    (hi : ∀ n x, H n (s (n+1) x) = 0)
    (ph : ∀ n x, p n (H n x) = 0)
    (hh : ∀ n x, H n (H (n+1) x) = 0) :
    LHSplit C V s p (fun n => -(H n)) := by
  refine ⟨ds,pd,ps,?_,?_,?_,?_⟩
  · intro n x
    rw [LinearMap.neg_apply,map_neg,LinearMap.neg_apply,← neg_add,deforms]
    abel
  · intro n x
    rw [LinearMap.neg_apply,hi,neg_zero]
  · intro n x
    rw [LinearMap.neg_apply,map_neg,ph,neg_zero]
  · intro n x
    rw [LinearMap.neg_apply,LinearMap.neg_apply,map_neg,hh,neg_zero,neg_zero]

open PointRecovery.Morita
theorem fibre_lh {I : Type} [Fintype I] {b : I → FormalDiagonalHessian.P k I}
    (A : Retraction b) :
    LHSplit (SideData.KoszulC b) (fun n => J I n → k) A.s A.p (fun n => -(A.t n)) :=
  signed _ _ A.s A.p A.t A.ds A.pd A.ps A.deforms A.ts A.pt A.tt

theorem whole_lh {D : Category.{0,0,1} k} {E T : D.Obj} {S : ShiftRows D E T}
    (A : ShiftRows.Native.UnitSDR S) (i j : ShiftRows.Slot.{0}) :
    LHSplit (ShiftRows.Native.Ch S i j) (S.space i j)
      (A.inc i j) (A.proj i j) (fun n => -(A.h i j n)) :=
  signed _ _ (A.inc i j) (A.proj i j) (A.h i j)
    (A.di i j) (A.pd i j) (A.pi i j) (A.deforms i j) (A.hi i j) (A.ph i j) (A.hh i j)

#print axioms fibre_lh
#print axioms whole_lh
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
