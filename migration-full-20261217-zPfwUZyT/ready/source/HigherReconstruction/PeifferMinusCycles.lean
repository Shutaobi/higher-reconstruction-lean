import HigherReconstruction.PeifferThreeData
import HigherReconstruction.PeifferPresentation

/-! # Transporting Booth and the actual degree −1 chains to the chosen presentation -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open HHPrimitive HHBarMap HHBarMap.DGSide COS Periodic
open PeifferLinear PeifferBridge TwoTerm
universe u
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]


def compare {L : AlgebraDG k} (b : Booth (full W) L) :
    Booth (COS.side (presentation W)) L where
  xi := ((basis W).strict (augmentation W)).thenMap b.xi
  comparison i hi := by
    let j := (basis W).strict (augmentation W)
    change Function.Bijective ((j.thenMap b.xi).onH i)
    have e : ⇑((j.thenMap b.xi).onH i) = (b.xi.onH i) ∘ (j.onH i) :=
      funext (StrictDG.thenMap_H j b.xi i)
    rw [e]
    exact (b.comparison i hi).comp ((basis W).qi (augmentation W) i)

theorem pD : (presentation W).dQ = W.d :=
  (basis W).dQ_eq (augmentation W)

theorem pW (i : ℤ) : (presentation W).weight i = W.signedPiece i :=
  (basis W).weight_eq (augmentation W) i

set_option maxHeartbeats 600000

def raw : W.words.fragment.Z →ₗ[k] HHSemi.cycles (presentation W) (-1) where
  toFun z := ⟨W.in1 z.val, by
    constructor
    · rw [pW]
      exact W.mem_in1 z.val
    · change (presentation W).dQ (W.in1 z.val) = 0
      rw [pD]
      exact (W.d_in1 z.val).trans ((congrArg W.i (show W.words.d₁ z.val = 0 from z.property)).trans (map_zero _))⟩
  map_add' x y := Subtype.ext (map_add W.in1 _ _)
  map_smul' c x := Subtype.ext (map_smul W.in1 c _)

theorem rawOnto : Function.Surjective (raw W) := by
  intro z
  have hz : z.val ∈ (presentation W).weight (-1) := z.property.1
  rw [pW] at hz
  obtain ⟨u,hu⟩ := W.onto1 ⟨z.val,hz⟩
  change W.in1 u = z.val at hu
  have hc : (presentation W).dQ z.val = 0 := z.property.2
  rw [pD,← hu] at hc
  have hci : W.i (W.words.d₁ u) = 0 := (W.d_in1 u).symm.trans hc
  have h : W.words.d₁ u = 0 := by
    rw [← W.out0_i (W.words.d₁ u),hci,map_zero]
  exact ⟨⟨u,h⟩, Subtype.ext hu⟩

private def lowerMinus {U V M : Type u} [AddCommGroup U] [AddCommGroup V] [AddCommGroup M]
    [Module k U] [Module k V] [Module k M] (X : TwoTerm.Fragment k Λ U V) (f : X.Z →ₗ[k] M)
    (h : ∀ v, f (X.intoCycles v) = 0) : X.Hminus →ₗ[k] M :=
  (LinearMap.range X.intoCycles).liftQ f (by rintro _ ⟨v,rfl⟩; exact h v)

def rawClass : W.words.fragment.Z →ₗ[k] HHSemi.Cohom (presentation W) (-1) :=
  (HHSemi.cls (presentation W) (-1)).comp (raw W)

theorem rawBoundary (v : W.words.V) : rawClass W (W.words.fragment.intoCycles v) = 0 := by
  apply (HHSemi.cls_zero (presentation W) (raw W (W.words.fragment.intoCycles v))).mpr
  refine ⟨W.in2 v,?_,?_⟩
  · rw [pW]
    exact W.mem_in2 v
  · rw [pD]
    exact W.d_in2 v

set_option maxHeartbeats 200000 in
def descendMinus :=
  lowerMinus (M := HHSemi.Cohom (presentation W) (-1)) W.words.fragment (rawClass W) (rawBoundary W)

theorem descendMinus_mk (z : W.words.fragment.Z) :
    descendMinus W (W.words.fragment.classOf z) = HHSemi.cls (presentation W) (-1) (raw W z) := rfl

#print axioms compare
#print axioms descendMinus
#print axioms rawOnto
end HigherReconstruction.PeifferBar.Adjoined

