import HigherReconstruction.HR67VdBSameChosenPureSpliceInputs
import HigherReconstruction.HR67VdBSameChosenLengthRetag
import HigherReconstruction.HR67VdBOriginalThreeCutFactors

/-! The two nested pure values of the same chosen splice agree after
transporting only the output length proof. The two cuts expose the
same original ordered three word factors. This does not identify the
two nested balanced tensor domains or assume an associator. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient

universe u
variable {k I X Y : Type u} [Field k] [Fintype I]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  {B : I → I → Type u} [∀ i j, Finite (B i j)]
  (LX RX : (I → k) →ₐ[k] Module.End k X) (LY RY : (I → k) →ₐ[k] Module.End k Y)
  (commX : ∀ s t : I → k, Commute (LX s) (RX t))
  (commY : ∀ s t : I → k, Commute (LY s) (RY t))
  (basis : ∀ i j, Module.Basis (B i j) k (VdBActualForwardCorners LX RX i j))
  (eta : ∀ i j, VdBActualReverseCorners LY RY i j ≃ₗ[k]
    (VdBActualForwardCorners LX RX i j →ₗ[k] k))

local notation "Γv" => PCDual.GZ.gamma (vdBChosenQuiver B)
local notation "P" => vdBSameChosenNativePower LX RX LY RY commX commY basis eta
local notation "splice" => vdBSameChosenSplicePure LX RX LY RY commX commY basis eta

theorem vdBSameChosenSplicePure_assoc (n m r : ℕ) (x : (P n).carrier)
    (y : (P m).carrier) (z : (P r).carrier) :
    let U := P ((n+m)+r)
    let W := P (n+(m+r))
    letI : AddCommGroup U.carrier := U.add
    letI : AddCommGroup W.carrier := W.add
    vdBIndexedCarrierRetag P (Nat.add_assoc n m r)
        (splice (n+m) r (splice n m x y) z) =
      splice n (m+r) x (splice m r y z) := by
  let U := P ((n+m)+r)
  let W := P (n+(m+r))
  letI : AddCommGroup U.carrier := U.add
  letI : AddCommGroup W.carrier := W.add
  let L : U.carrier := splice (n+m) r (splice n m x y) z
  let R : W.carrier := splice n (m+r) x (splice m r y z)
  let h : (n+m)+r = n+(m+r) := Nat.add_assoc n m r
  change vdBIndexedCarrierRetag P h L = R
  apply W.read_injective
  funext p
  let p₀ : OriginalLengthWord Γv ((n+m)+r) := ⟨p.val, p.property.trans h.symm⟩
  let p₁ := vdBOriginalPathAddAssoc Γv n m r p₀
  have hp : p₁ = p := Subtype.ext rfl
  let c := vdBOriginalLengthCutAt Γv (n+m) r p₀
  let d := vdBOriginalLengthCutAt Γv n m c.val.1
  let e := vdBOriginalLengthCutAt Γv n (m+r) p₁
  let f := vdBOriginalLengthCutAt Γv m r e.val.2
  have hcuts : (e.val.1, (f.val.1, f.val.2)) = (d.val.1, (d.val.2, c.val.2)) :=
    vdBOriginalThreeCut_factors Γv n m r p₀
  have ha : e.val.1 = d.val.1 := congrArg
    (fun t : OriginalLengthWord Γv n × (OriginalLengthWord Γv m × OriginalLengthWord Γv r) => t.1)
    hcuts
  have hb : f.val.1 = d.val.2 := congrArg
    (fun t : OriginalLengthWord Γv n × (OriginalLengthWord Γv m × OriginalLengthWord Γv r) => t.2.1)
    hcuts
  have hc : f.val.2 = c.val.2 := congrArg
    (fun t : OriginalLengthWord Γv n × (OriginalLengthWord Γv m × OriginalLengthWord Γv r) => t.2.2)
    hcuts
  have hL : U.read L p₀ =
      ((P n).read x d.val.1 * (P m).read y d.val.2) * (P r).read z c.val.2 := by
    calc
      _ = (P (n+m)).read (splice n m x y) c.val.1 * (P r).read z c.val.2 :=
        vdBSameChosenSplicePure_read LX RX LY RY commX commY basis eta (n+m) r
          (splice n m x y) z p₀
      _ = _ := congrArg (fun a : k => a * (P r).read z c.val.2)
        (vdBSameChosenSplicePure_read LX RX LY RY commX commY basis eta n m x y c.val.1)
  have hR : W.read R p₁ =
      (P n).read x d.val.1 * ((P m).read y d.val.2 * (P r).read z c.val.2) := by
    calc
      _ = (P n).read x e.val.1 * (P (m+r)).read (splice m r y z) e.val.2 :=
        vdBSameChosenSplicePure_read LX RX LY RY commX commY basis eta n (m+r)
          x (splice m r y z) p₁
      _ = (P n).read x e.val.1 * ((P m).read y f.val.1 * (P r).read z f.val.2) :=
        congrArg (fun a : k => (P n).read x e.val.1 * a)
          (vdBSameChosenSplicePure_read LX RX LY RY commX commY basis eta m r y z e.val.2)
      _ = _ := by rw [ha, hb, hc]
  calc
    _ = W.read (vdBIndexedCarrierRetag P h L) p₁ :=
      congrArg (W.read (vdBIndexedCarrierRetag P h L)) hp.symm
    _ = U.read L p₀ := vdBIndexedCarrierRetag_read P h L p₀.val p₀.property
    _ = ((P n).read x d.val.1 * (P m).read y d.val.2) * (P r).read z c.val.2 := hL
    _ = (P n).read x d.val.1 * ((P m).read y d.val.2 * (P r).read z c.val.2) := mul_assoc _ _ _
    _ = W.read R p₁ := hR.symm
    _ = _ := congrArg (W.read R) hp

#print axioms vdBSameChosenSplicePure_assoc
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
