import HigherReconstruction.DiagonalBRTVNativeBoundedZeroTable31
import HigherReconstruction.DiagonalBRTVNativeHomotopyIffDelta31
import HigherReconstruction.DiagonalBRTVOriginalTableHZeroCategory31

/-! Ordinary chain maps descend to the H⁰ of the precise raw
length-zero bounded table, and its kernel relation is the verified
native K^b homotopy relation. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open CategoryTheory BoundedCoh PointRecovery.Morita
open BoundedCoh.NativeHomotopy (NativeHomotopic)
open BoundedCoh.NativeMinus (nativeHomotopic_has_delta nativeHomotopic_of_delta31)
open DiagonalClasses (cls cls_eq)
open DiagonalEnriched (boundaries boundary_at)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B C : BoundedCoh R}
local notation "T" => nativeBoundedZeroTable31 k K

def nativeBoundedZeroChainCycle31 (f : A ⟶ B) : (T).ZMap A B 0 :=
  nativeBoundedZeroCycle31 k K 0 (nativeCycles A B f).val (nativeCycles A B f).property

theorem nativeBoundedZeroChainCycle_comp31 (f : A ⟶ B) (g : B ⟶ C) :
    nativeBoundedZeroChainCycle31 k K (f ≫ g) =
      (T).zcomp (zero_add (0:ℤ)) (nativeBoundedZeroChainCycle31 k K g)
        (nativeBoundedZeroChainCycle31 k K f) := by
  apply Subtype.ext
  change ULift.up (nativeCycles A C (f ≫ g)).val =
    nativeZeroMul31 k K (zero_add (0:ℤ)) (ULift.up (nativeCycles B C g).val)
      (ULift.up (nativeCycles A B f).val)
  rw [nativeZeroMul_read31,regrade_refl_word]
  exact congrArg ULift.up (nativeCycles_comp g f)

def nativeBoundedZeroHZeroFromChain31 : BoundedCoh R ⥤ Table.OriginalHZeroObj31 T where
  obj A := ⟨A⟩
  map f := Table.degreeZero (nativeBoundedZeroChainCycle31 k K f)
  map_id _ := rfl
  map_comp f g := by
    change Table.degreeZero (nativeBoundedZeroChainCycle31 k K (f ≫ g)) =
      (T).comp (zero_add (0:ℤ)) (Table.degreeZero (nativeBoundedZeroChainCycle31 k K g))
        (Table.degreeZero (nativeBoundedZeroChainCycle31 k K f))
    rw [nativeBoundedZeroChainCycle_comp31]
    exact ((T).comp_cls (zero_add (0:ℤ)) (nativeBoundedZeroChainCycle31 k K g)
      (nativeBoundedZeroChainCycle31 k K f)).symm

theorem nativeBoundedZeroHZero_eq_iff31 (f g : A ⟶ B) :
    (nativeBoundedZeroHZeroFromChain31 k K).map f = (nativeBoundedZeroHZeroFromChain31 k K).map g ↔
      NativeHomotopic (A:=A) (B:=B) f g := by
  let x := nativeBoundedZeroChainCycle31 k K f
  let y := nativeBoundedZeroChainCycle31 k K g
  let H := (T).hom A B
  let w : H.X ((-1:ℤ)+1) := by
    change H.X 0
    exact x.val-y.val
  have hb := boundary_at (D:=H) (n:=(-1:ℤ)) w
  constructor
  · intro eq
    have hw : w ∈ boundaries H ((-1:ℤ)+1) := (cls_eq x y).mp eq
    obtain ⟨a,ha⟩ := hb.mp hw
    exact nativeHomotopic_of_delta31 a.down
      (congrArg (fun z : (block k K A 0 B 0 : Type (u+1)) => z.down) ha)
  · intro h
    obtain ⟨a,ha⟩ := nativeHomotopic_has_delta h
    have hw : w ∈ boundaries H ((-1:ℤ)+1) := hb.mpr
      ⟨ULift.up a, congrArg (fun z : Homogeneous A B 0 =>
        (ULift.up z : (block k K A 0 B 0 : Type (u+1)))) ha⟩
    exact (cls_eq x y).mpr hw

theorem nativeBoundedZeroHZero_chain_surj31 {A B : BoundedCoh R}
    (a : (T).Hom A B 0) : ∃ f : A ⟶ B, (nativeBoundedZeroHZeroFromChain31 k K).map f = a := by
  obtain ⟨x,rfl⟩ := (DiagonalClasses.exacts ((T).hom A B) 0).mkQ_surjective a
  let v : {g : Homogeneous A B 0 // delta 0 g = 0} :=
    ⟨x.val.down, congrArg (fun z : (block k K A 0 B 1 : Type (u+1)) => z.down) x.property⟩
  refine ⟨(nativeCycles A B).symm v, ?_⟩
  apply congrArg (cls ((T).hom A B) 0)
  apply Subtype.ext
  change ULift.up ((nativeCycles A B) ((nativeCycles A B).symm v)).val = x.val
  rw [Equiv.apply_symm_apply]
  exact ULift.up_down _

#print axioms nativeBoundedZeroChainCycle_comp31
#print axioms nativeBoundedZeroHZero_eq_iff31
#print axioms nativeBoundedZeroHZero_chain_surj31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
