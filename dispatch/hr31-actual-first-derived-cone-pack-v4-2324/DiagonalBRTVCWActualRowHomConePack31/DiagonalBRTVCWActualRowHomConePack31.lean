import HigherReconstruction.DiagonalBRTVCWActualRowHomAcyclic31
import HigherReconstruction.DiagonalBRTVCWActualOmegaPreConeRows31

/-! The same actual internal precomposition cone is identified, on its
literal two summands, with Hom out of the mapping cone of the actual
native source-tensor chain map. The sign on the shifted input is the
verified Chen–Wang internal sign. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.CWArityRows31
open DiagonalTower (Chain)
open DiagonalTriangle (mappingCone)
open BoundedSourceTensor (source sourceD sourceChain)
open BoundedSingularStage (Carrier idx)
open BoundedSingularInternal (internalStage_apply preCast pre_idx move move_comp move_refl)
open BoundedSingularPreStage (pre)
open BoundedInternal (internalSign)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B : BoundedCoh R}
variable (f : Chain A.cochain B.cochain) (T : BoundedCoh R) (p t : ℕ)
local notation "U" => source k A p
local notation "V" => source k B p
local notation "M" => mappingCone (sourceChain k (A:=A) (B:=B) p f)

theorem omegaRowD_read_source31 (A₀ T₀ : BoundedCoh R) (p₀ t₀ : ℕ) (q : ℤ)
    (x : OmegaRow31 k A₀ T₀ p₀ t₀ q) :
    (omegaRowComplex31 k A₀ T₀ p₀ t₀).d q x =
      cwRowHomD31 k (X:=source k A₀ p₀) (T:=T₀) p₀ t₀ q x := by
  let a := omegaPlaceRow31 k x
  have ha : a p₀ = x := omegaPlaceRow_same31 k x
  have h := omegaRowD_read31 k p₀ t₀ q a
  rw [ha] at h
  funext i
  apply LinearMap.ext
  intro z
  change omegaRowD31 k A₀ T₀ p₀ t₀ q x i z =
    cwRowHomD31 k (X:=source k A₀ p₀) (T:=T₀) p₀ t₀ q x i z
  rw [h,internalStage_apply,cwRowHomD_apply31,ha]
  rfl

theorem omegaRowPre_read_source31 (q : ℤ) (a : OmegaRow31 k B T p t q)
    (i : ℤ) (x : (U).X i) :
    omegaRowPreMap31 k f T p t q a i x = a i ((sourceChain k (A:=A) (B:=B) p f).app i x) := by
  let x₀ := omegaPlaceRow31 k a
  have ha : x₀ p = a := omegaPlaceRow_same31 k a
  have h := omegaRowPre_read31 k f p t q x₀
  rw [ha] at h
  rw [h]
  change x₀ p i ((sourceChain k (A:=A) (B:=B) p f).app i x) = _
  rw [ha]

def cwRowConePack31 (q : ℤ) (a : (ActualOmegaRowCone31 k f T t p).X q) :
    CWRowHom31 k M T p t (q+1) := fun i =>
  (a.2 i).comp (LinearMap.fst k ((V).X i) ((U).X (i+1))) +
    internalSign k q p • (preCast k T q p t i).comp
      ((a.1 (i+1)).comp (LinearMap.snd k ((V).X i) ((U).X (i+1))))

theorem cwRowConePack_apply31 (q : ℤ) (a : (ActualOmegaRowCone31 k f T t p).X q)
    (i : ℤ) (y : (V).X i) (x : (U).X (i+1)) :
    cwRowConePack31 k f T p t q a i (y,x) =
      a.2 i y + internalSign k q p • preCast k T q p t i (a.1 (i+1) x) := rfl

theorem cwRowConePack_zero31 (q : ℤ) : cwRowConePack31 k f T p t q 0 = 0 := by
  funext i
  apply LinearMap.ext
  rintro ⟨y,x⟩
  rw [cwRowConePack_apply31]
  change (0 : stage k (T.term (idx (q+1) p t i)) t) +
    internalSign k q p • preCast k T q p t i 0 = 0
  rw [map_zero,smul_zero,zero_add]

theorem cwRowCone_move_preCancel31 (q i : ℤ)
    (x : stage k (T.term (idx q p t (i+1))) t) :
    move k T t (pre_idx q p t i).symm (preCast k T q p t i x) = x := by
  rw [preCast,move_comp]
  exact LinearMap.congr_fun (move_refl k T t _) x

theorem cwRowCone_pre_moveCancel31 (q i : ℤ)
    (x : stage k (T.term (idx (q+1) p t i)) t) :
    preCast k T q p t i (move k T t (pre_idx q p t i).symm x) = x := by
  rw [preCast,move_comp]
  exact LinearMap.congr_fun (move_refl k T t _) x

theorem cwRowConePack_injective31 (q : ℤ) : Function.Injective (cwRowConePack31 k f T p t q) := by
  intro a b h
  apply Prod.ext
  · funext j
    apply LinearMap.ext
    obtain ⟨i,rfl⟩ : ∃ i : ℤ, j=i+1 := ⟨j-1,by omega⟩
    intro x
    have h' := LinearMap.congr_fun (congrFun h i) ((0 : (V).X i),x)
    simp only [cwRowConePack_apply31,map_zero,zero_add] at h'
    have e := congrArg (fun y => internalSign k q p • move k T t (pre_idx q p t i).symm y) h'
    simpa only [map_smul,smul_smul,cwInternalSignSq31,one_smul,cwRowCone_move_preCancel31] using e
  · funext i
    apply LinearMap.ext
    intro y
    have h' := LinearMap.congr_fun (congrFun h i) (y,(0 : (U).X (i+1)))
    simp only [cwRowConePack_apply31,map_zero,smul_zero,add_zero] at h'
    exact h'

def cwRowConeUnpack31 (q : ℤ) (a : CWRowHom31 k M T p t (q+1)) :
    (ActualOmegaRowCone31 k f T t p).X q :=
  (cwFromSuccessor31 (Z:=fun i => (U).X i →ₗ[k] stage k (T.term (idx q p t i)) t)
    (fun i => internalSign k q p • (move k T t (pre_idx q p t i).symm).comp
      ((a i).comp (LinearMap.inr k ((V).X i) ((U).X (i+1))))),
   fun i => (a i).comp (LinearMap.inl k ((V).X i) ((U).X (i+1))))

theorem cwRowConeUnpack_left_apply31 (q i : ℤ) (a : CWRowHom31 k M T p t (q+1))
    (x : (U).X (i+1)) :
    (cwRowConeUnpack31 k f T p t q a).1 (i+1) x =
      internalSign k q p • move k T t (pre_idx q p t i).symm (a i (0,x)) := by
  change cwFromSuccessor31 (Z:=fun j => (U).X j →ₗ[k] stage k (T.term (idx q p t j)) t)
    (fun j => internalSign k q p • (move k T t (pre_idx q p t j).symm).comp
      ((a j).comp (LinearMap.inr k ((V).X j) ((U).X (j+1))))) (i+1) x = _
  rw [cwFromSuccessor_apply31]
  rfl

theorem cwRowConeUnpack_right_apply31 (q i : ℤ) (a : CWRowHom31 k M T p t (q+1))
    (y : (V).X i) : (cwRowConeUnpack31 k f T p t q a).2 i y = a i (y,0) := rfl

theorem cwRowConePack_unpack31 (q : ℤ) (a : CWRowHom31 k M T p t (q+1)) :
    cwRowConePack31 k f T p t q (cwRowConeUnpack31 k f T p t q a) = a := by
  funext i
  apply LinearMap.ext
  rintro ⟨y,x⟩
  rw [cwRowConePack_apply31,cwRowConeUnpack_left_apply31,cwRowConeUnpack_right_apply31,map_smul,smul_smul,
    cwInternalSignSq31,one_smul,cwRowCone_pre_moveCancel31,← map_add]
  exact congrArg (a i) (Prod.ext (add_zero y) (zero_add x))

#print axioms omegaRowD_read_source31
#print axioms omegaRowPre_read_source31
#print axioms cwRowConePack_injective31
#print axioms cwRowConePack_unpack31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.CWArityRows31
end
