import HigherReconstruction.HR67VdBTransportedLengthSpliceMatchingRead
import HigherReconstruction.HR67VdBOriginalIndexedPairExterior

/-! Retype the very same splice as an exterior-linear map, separately
with the actual stored left and original right actions on its output.
The underlying additive map does not change. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient
open scoped TensorProduct

universe u
variable {k I J : Type u} [Field k] [Fintype I] [Fintype J]
  {q : GradedQuiver I J} {n m : ℕ}
  (A : VdBLeftIndexedLayer (k:=k) q n)
  (D : VdBLeftIndexedLayer (k:=k) q m)
  (C : VdBLeftIndexedLayer (k:=k) q (n+m))

local notation "M" => VdBOriginalLengthJunction q n m
local notation "Q" => A.carrier ⊗[I → k] D.carrier
local notation "N" => OriginalLengthWord q (n+m)
local notation "Cut" => vdBOriginalLengthCutAt q n m
local notation "CutMid" => vdBOriginalLengthCutMiddle q n m
local notation "Src" => (fun p : M => originalWordStart q n (Prod.fst (Subtype.val p)))
local notation "Dst" => (fun p : M => originalWordFinish q m (Prod.snd (Subtype.val p)))
local notation "Middle" => matchingEndpointLabel (originalWordFinish q n) (originalWordStart q m)

theorem vdBTransportedLengthSplice_exterior_smul (s : I → k) :
    letI : AddCommGroup A.carrier := A.add
    letI : AddCommGroup D.carrier := D.add
    letI : AddCommGroup C.carrier := C.add
    letI : Module (I → k) A.carrier := A.right
    letI : Module (I → k) D.carrier := D.left
    letI : Module (I → k) C.carrier := vdBIndexedLayerCoordModule C CutMid
    let μ := vdBTransportedLengthSplice A D C
    ∀ w : Q,
      let l : Q := vdBOriginalIndexedPairExteriorAct A D Src s w
      let r : Q := vdBOriginalIndexedPairExteriorAct A D Dst s w
      μ l = C.leftAct s (μ w) ∧ μ r = C.rightAct s (μ w) := by
  letI : AddCommGroup A.carrier := A.add
  letI : AddCommGroup D.carrier := D.add
  letI : AddCommGroup C.carrier := C.add
  letI : Module (I → k) A.carrier := A.right
  letI : Module (I → k) D.carrier := D.left
  letI : Module (I → k) C.carrier := vdBIndexedLayerCoordModule C CutMid
  letI : Module (I → k) (M → k) := endpointModule (k:=k) Middle
  let μ := vdBTransportedLengthSplice A D C
  let E : Q ≃ₗ[I → k] (M → k) := vdBOriginalIndexedPairMatchingEquiv A D
  have hread (t : Q) (p : N) : C.read (μ t) p = E t (Cut p) :=
    vdBTransportedLengthSplice_matching_read A D C t p
  change ∀ w : Q,
    let l : Q := vdBOriginalIndexedPairExteriorAct A D Src s w
    let r : Q := vdBOriginalIndexedPairExteriorAct A D Dst s w
    μ l = C.leftAct s (μ w) ∧ μ r = C.rightAct s (μ w)
  intro w
  let l : Q := vdBOriginalIndexedPairExteriorAct A D Src s w
  let r : Q := vdBOriginalIndexedPairExteriorAct A D Dst s w
  change μ l = C.leftAct s (μ w) ∧ μ r = C.rightAct s (μ w)
  constructor
  · apply C.read_injective
    funext p
    have hs : Src (Cut p) = originalWordStart q (n+m) p :=
      (vdBOriginalLengthCutAt_read q n m p).1
    calc
      _ = E l (Cut p) := hread l p
      _ = s (Src (Cut p)) * E w (Cut p) :=
        vdBOriginalIndexedPairExterior_smul_read A D Src s w (Cut p)
      _ = s (originalWordStart q (n+m) p) * C.read (μ w) p := by rw [hs, hread]
      _ = _ := (C.read_leftAct s (μ w) p).symm
  · apply C.read_injective
    funext p
    let c := Cut p
    have ht : Dst c = originalWordFinish q (n+m) p :=
      (originalLengthWordAppend_finish q c.val.1 c.val.2 c.property).symm.trans
        (congrArg (originalWordFinish q (n+m)) (vdBOriginalLengthCutAt_reappend q n m p))
    calc
      _ = E r c := hread r p
      _ = s (Dst c) * E w c :=
        vdBOriginalIndexedPairExterior_smul_read A D Dst s w c
      _ = s (originalWordFinish q (n+m) p) * C.read (μ w) p := by rw [ht, hread]
      _ = _ := (C.read_rightAct s (μ w) p).symm

def vdBTransportedLengthSpliceLeftLinear :
    letI : AddCommGroup A.carrier := A.add
    letI : AddCommGroup D.carrier := D.add
    letI : AddCommGroup C.carrier := C.add
    letI : Module (I → k) A.carrier := A.right
    letI : Module (I → k) D.carrier := D.left
    letI : Module (I → k) Q := vdBOriginalIndexedPairLeftModule A D
    letI : Module (I → k) C.carrier := C.left
    Q →ₗ[I → k] C.carrier := by
  letI : AddCommGroup A.carrier := A.add
  letI : AddCommGroup D.carrier := D.add
  letI : AddCommGroup C.carrier := C.add
  letI : Module (I → k) A.carrier := A.right
  letI : Module (I → k) D.carrier := D.left
  letI : Module (I → k) C.carrier := vdBIndexedLayerCoordModule C CutMid
  let μ := vdBTransportedLengthSplice A D C
  letI : Module (I → k) Q := vdBOriginalIndexedPairLeftModule A D
  letI : Module (I → k) C.carrier := C.left
  exact
    { toFun := fun w => μ w
      map_add' := fun u v => map_add μ u v
      map_smul' := fun s w => (vdBTransportedLengthSplice_exterior_smul A D C s w).1 }

def vdBTransportedLengthSpliceRightLinear :
    letI : AddCommGroup A.carrier := A.add
    letI : AddCommGroup D.carrier := D.add
    letI : AddCommGroup C.carrier := C.add
    letI : Module (I → k) A.carrier := A.right
    letI : Module (I → k) D.carrier := D.left
    letI : Module (I → k) Q := vdBOriginalIndexedPairRightModule A D
    letI : Module (I → k) C.carrier := C.right
    Q →ₗ[I → k] C.carrier := by
  letI : AddCommGroup A.carrier := A.add
  letI : AddCommGroup D.carrier := D.add
  letI : AddCommGroup C.carrier := C.add
  letI : Module (I → k) A.carrier := A.right
  letI : Module (I → k) D.carrier := D.left
  letI : Module (I → k) C.carrier := vdBIndexedLayerCoordModule C CutMid
  let μ := vdBTransportedLengthSplice A D C
  letI : Module (I → k) Q := vdBOriginalIndexedPairRightModule A D
  letI : Module (I → k) C.carrier := C.right
  exact
    { toFun := fun w => μ w
      map_add' := fun u v => map_add μ u v
      map_smul' := fun s w => (vdBTransportedLengthSplice_exterior_smul A D C s w).2 }

theorem vdBTransportedLengthSplice_exterior_toAddMonoidHom :
    letI : AddCommGroup A.carrier := A.add
    letI : AddCommGroup D.carrier := D.add
    letI : AddCommGroup C.carrier := C.add
    letI : Module (I → k) A.carrier := A.right
    letI : Module (I → k) D.carrier := D.left
    letI : Module (I → k) C.carrier := vdBIndexedLayerCoordModule C CutMid
    let μ := vdBTransportedLengthSplice A D C
    let originalAdd : Q →+ C.carrier := μ.toAddMonoidHom
    let leftAdd : Q →+ C.carrier :=
      letI : Module (I → k) Q := vdBOriginalIndexedPairLeftModule A D
      letI : Module (I → k) C.carrier := C.left
      let f : Q →ₗ[I → k] C.carrier := vdBTransportedLengthSpliceLeftLinear A D C
      f.toAddMonoidHom
    let rightAdd : Q →+ C.carrier :=
      letI : Module (I → k) Q := vdBOriginalIndexedPairRightModule A D
      letI : Module (I → k) C.carrier := C.right
      let f : Q →ₗ[I → k] C.carrier := vdBTransportedLengthSpliceRightLinear A D C
      f.toAddMonoidHom
    leftAdd = originalAdd ∧ rightAdd = originalAdd :=
  ⟨rfl, rfl⟩

#print axioms vdBTransportedLengthSplice_exterior_smul
#print axioms vdBTransportedLengthSpliceLeftLinear
#print axioms vdBTransportedLengthSpliceRightLinear
#print axioms vdBTransportedLengthSplice_exterior_toAddMonoidHom
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
