import HigherReconstruction.DiagonalWalkActualInsertionTerm31
import HigherReconstruction.DiagonalWalkTableHomLiftSignedOps31
import HigherReconstruction.DiagonalWalkTableHomLiftActualCochain31
import HigherReconstruction.DiagonalBRTVResidueLiteralKellerGraph31

/-! One native suspended brace summand at one literal right split v|u|w.
The letter inserted is the evaluation on u, of degree deg(u)+q+1;
the frozen crossing sign is q·deg(v), not the cup sign. No summation
over endings/beginnings or bracket is taken. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita TableHomLift31 DiagonalWeights
open Table.Walk
universe u v t
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {x y z d : S.supported.Obj} {p q n : ℤ}

private abbrev originalResidueRightBraceSupport31 (S : Singularity k R) := S.supported.dg
local notation "D₀" => originalResidueRightBraceSupport31 S
local notation "G" => originalResidueGraph31 S
local notation "F" => originalResidueFullSingleton31 S
local notation "j₀" => Table.Graph.right (F)
local notation "jUp" => Table.Graph.rightHomLift31 (F)

private theorem insertionSlot_same_words31 {T : Type t} {L : Table.{u,v,t} k T}
    {x y z d : T} {j r n : ℤ} (f : TermsAt L r)
    {v₁ v₂ : Table.Walk L y z} {w₁ w₂ : Table.Walk L x d}
    (ev : v₁ = v₂) (ew : w₁ = w₂)
    (h₁ : v₁.deg+(j-1+w₁.deg)+r=n) (h₂ : v₂.deg+(j-1+w₂.deg)+r=n)
    (a : (L.hom d y).X j) :
    Slot f v₁ w₁ h₁ a = Slot f v₂ w₂ h₂ a := by
  subst v₂
  subst w₂
  rfl

theorem originalResidueGraphRightSingleInsertion_up31
    (f : multilinearTerms31 (G) (p+1)) (g : multilinearTerms31 (G) (q+1))
    (v : Table.Walk (liftTable (D₀)) d z) (u₁ : Table.Walk (liftTable (D₀)) y d)
    (w : Table.Walk (liftTable (D₀)) x y) (h : v.deg+u₁.deg+w.deg+(p+q+1)=n) :
    twist (q*(v.map (jUp)).deg)
      (insertionTerm31 (rawCoeff31 ((homLiftActualWalkCochain31 (G) f).val))
        (rawCoeff31 ((homLiftActualWalkCochain31 (G) g).val))
        (v.map (jUp)) (u₁.map (jUp)) (w.map (jUp)) (by simpa only [deg_map] using h)) =
    componentEquiv ((D₀).hom x z) n
      (twist (q*((homLiftWalkDown31 (D₀) v).map (j₀)).deg)
        (insertionTerm31 (rawCoeff31 f.val) (rawCoeff31 g.val)
          ((homLiftWalkDown31 (D₀) v).map (j₀)) ((homLiftWalkDown31 (D₀) u₁).map (j₀))
          ((homLiftWalkDown31 (D₀) w).map (j₀)) (by simpa only [deg_map,homLiftWalkDown_deg31] using h))) := by
  let vUp := v.map (jUp)
  let midUp := u₁.map (jUp)
  let wUp := w.map (jUp)
  let vOld := (homLiftWalkDown31 (D₀) v).map (j₀)
  let midOld := (homLiftWalkDown31 (D₀) u₁).map (j₀)
  let wOld := (homLiftWalkDown31 (D₀) w).map (j₀)
  let j := u₁.deg+(q+1)
  let fUp := homLiftActualWalkCochain31 (G) f
  let gUp := homLiftActualWalkCochain31 (G) g
  have hu : midUp.deg+(q+1)=j := by simp only [midUp,j,deg_map]
  have h₀ : midOld.deg+(q+1)=j := by simp only [midOld,j,deg_map,homLiftWalkDown_deg31]
  let a : ((G).hom (.inr y) (.inr d)).X j := rawCoeff31 g.val midOld h₀
  let E := componentEquiv ((G).hom (.inr y) (.inr d)) j
  have hm : (homLiftWalkDown31 (G) midUp).deg+(q+1)=j :=
    (congrArg (fun i : ℤ => i+(q+1)) (homLiftWalkDown_deg31 (G) midUp)).trans hu
  have hb := congrArg (fun t : TermsAt (liftTable (G)) (q+1) => t midUp hu)
    (homLiftActualWalkCochain_coeff31 (G) g)
  change rawCoeff31 gUp.val midUp hu =
    E (rawCoeff31 g.val (homLiftWalkDown31 (G) midUp) hm) at hb
  have ha : rawCoeff31 gUp.val midUp hu = E a :=
    hb.trans (congrArg (fun b : ((G).hom (.inr y) (.inr d)).X j => E b)
      (term_congr (r:=q+1) (n:=j) (rawCoeff31 g.val) (ea:=hm) (eb:=h₀)
        (homLiftWalkDown_right31 (F) u₁)))
  have hUp : vUp.deg+midUp.deg+wUp.deg+(p+q+1)=n := by
    simpa only [vUp,midUp,wUp,deg_map] using h
  have hOld : vOld.deg+midOld.deg+wOld.deg+(p+q+1)=n := by
    simpa only [vOld,midOld,wOld,deg_map,homLiftWalkDown_deg31] using h
  have hs : vUp.deg+(j-1+wUp.deg)+(p+1)=n := by omega
  have hs₀ : vOld.deg+(j-1+wOld.deg)+(p+1)=n := by omega
  have hsDown : (homLiftWalkDown31 (G) vUp).deg+(j-1+(homLiftWalkDown31 (G) wUp).deg)+(p+1)=n := by
    simpa only [homLiftWalkDown_deg31] using hs
  have hdV : homLiftWalkDown31 (G) vUp = vOld := homLiftWalkDown_right31 (F) v
  have hdW : homLiftWalkDown31 (G) wUp = wOld := homLiftWalkDown_right31 (F) w
  have hsRead :
      Slot (rawCoeff31 fUp.val) vUp wUp hs (E a) =
        componentEquiv ((G).hom (.inr x) (.inr z)) n (Slot (rawCoeff31 f.val) vOld wOld hs₀ a) := by
    change Slot (rawCoeff31 ((homLiftActualWalkCochain31 (G) f).val)) vUp wUp hs (E a) = _
    rw [homLiftActualWalkCochain_coeff31,homLiftTermsUp_slot31]
    apply congrArg (fun b : ((G).hom (.inr x) (.inr z)).X n => componentEquiv ((G).hom (.inr x) (.inr z)) n b)
    exact (slot_congr (rawCoeff31 f.val) (homLiftWalkDown31 (G) vUp)
      (homLiftWalkDown31 (G) wUp) (h:=hsDown) (E.symm_apply_apply a)).trans
        (insertionSlot_same_words31 (rawCoeff31 f.val) hdV hdW hsDown hs₀ a)
  have hi : insertionTerm31 (rawCoeff31 fUp.val) (rawCoeff31 gUp.val) vUp midUp wUp hUp =
      componentEquiv ((G).hom (.inr x) (.inr z)) n
        (insertionTerm31 (rawCoeff31 f.val) (rawCoeff31 g.val) vOld midOld wOld hOld) := by
    calc
      _ = Slot (rawCoeff31 fUp.val) vUp wUp hs (rawCoeff31 gUp.val midUp hu) :=
        (insertionSlot_regrade31 (rawCoeff31 fUp.val) (rawCoeff31 gUp.val) vUp midUp wUp hUp hu hs).symm
      _ = _ := (slot_congr (rawCoeff31 fUp.val) vUp wUp (h:=hs) ha).trans
        (hsRead.trans (congrArg
          (fun b : ((G).hom (.inr x) (.inr z)).X n => componentEquiv ((G).hom (.inr x) (.inr z)) n b)
          (insertionSlot_regrade31 (rawCoeff31 f.val) (rawCoeff31 g.val) vOld midOld wOld hOld h₀ hs₀)))
  change twist (q*vUp.deg)
      (insertionTerm31 (rawCoeff31 fUp.val) (rawCoeff31 gUp.val) vUp midUp wUp hUp) =
    componentEquiv ((G).hom (.inr x) (.inr z)) n
      (twist (q*vOld.deg) (insertionTerm31 (rawCoeff31 f.val) (rawCoeff31 g.val) vOld midOld wOld hOld))
  rw [hi,homLiftComponent_twist31]
  have hv : vUp.deg=vOld.deg := by simp only [vUp,vOld,deg_map,homLiftWalkDown_deg31]
  rw [hv]

#print axioms originalResidueGraphRightSingleInsertion_up31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
