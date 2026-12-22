import HigherReconstruction.HRMarkedWalkCupTransport
import HigherReconstruction.DiagonalWalkTableHomLiftSignedOps31
import HigherReconstruction.DiagonalWalkTableHomLiftActualCochain31
import HigherReconstruction.DiagonalBRTVResidueLiteralKellerGraph31

/-! A single literal cup cut on the right of the old κ graph.
Both coefficients are read on the same lowered right words. No
summation over cuts, brace operation, or product on classes is used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita TableHomLift31 DiagonalWeights
open Table.Walk
universe u v t
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {x y z : S.supported.Obj} {r s i n : ℤ}

private abbrev originalResidueRightCupSupport31 (S : Singularity k R) := S.supported.dg
local notation "D₀" => originalResidueRightCupSupport31 S
local notation "G" => originalResidueGraph31 S
local notation "F" => originalResidueFullSingleton31 S
local notation "j₀" => Table.Graph.right (F)
local notation "jUp" => Table.Graph.rightHomLift31 (F)

private theorem actualCupPiece_at_grades31 {T : Type t} (L : Table.{u,v,t} k T)
    {a b c : T} {r s i j n : ℤ} (f : TermsAt L r) (g : TermsAt L s)
    (v : Table.Walk L b c) (w : Table.Walk L a b)
    (h : v.deg+w.deg+(r+s)=n) (hv : v.deg+r=i) (hw : w.deg+s=j) (e : i+j=n) :
    auditCupPiece f g v w h = twist (s*v.deg) (L.m e (f v hv) (g w hw)) := by
  subst i
  subst j
  rfl

private theorem originalResidueRightCupCoefficient31
    (f : multilinearTerms31 (G) r) (v : Table.Walk (liftTable (D₀)) x y)
    (hu : (v.map (jUp)).deg+r=i)
    (hl : ((homLiftWalkDown31 (D₀) v).map (j₀)).deg+r=i) :
    rawCoeff31 ((homLiftActualWalkCochain31 (G) f).val) (v.map (jUp)) hu =
      componentEquiv ((G).hom (.inr x) (.inr y)) i
        (rawCoeff31 f.val ((homLiftWalkDown31 (D₀) v).map (j₀)) hl) := by
  let vUp := v.map (jUp)
  have hd : (homLiftWalkDown31 (G) vUp).deg+r=i :=
    (congrArg (fun d : ℤ => d+r) (homLiftWalkDown_deg31 (G) vUp)).trans hu
  have h := congrArg (fun t : TermsAt (liftTable (G)) r => t vUp hu)
    (homLiftActualWalkCochain_coeff31 (G) f)
  change rawCoeff31 ((homLiftActualWalkCochain31 (G) f).val) vUp hu =
    componentEquiv ((G).hom (.inr x) (.inr y)) i
      (rawCoeff31 f.val (homLiftWalkDown31 (G) vUp) hd) at h
  exact h.trans (congrArg
    (fun b : ((G).hom (.inr x) (.inr y)).X i => componentEquiv ((G).hom (.inr x) (.inr y)) i b)
    (term_congr (r:=r) (n:=i) (rawCoeff31 f.val) (ea:=hd) (eb:=hl) (homLiftWalkDown_right31 (F) v)))

theorem originalResidueGraphRightCupPiece_up31
    (f : multilinearTerms31 (G) r) (g : multilinearTerms31 (G) s)
    (v : Table.Walk (liftTable (D₀)) y z) (w : Table.Walk (liftTable (D₀)) x y)
    (h : v.deg+w.deg+(r+s)=n) :
    auditCupPiece (rawCoeff31 ((homLiftActualWalkCochain31 (G) f).val))
        (rawCoeff31 ((homLiftActualWalkCochain31 (G) g).val))
        (v.map (jUp)) (w.map (jUp)) (by simpa only [deg_map] using h) =
      componentEquiv ((D₀).hom x z) n
        (auditCupPiece (rawCoeff31 f.val) (rawCoeff31 g.val)
          ((homLiftWalkDown31 (D₀) v).map (j₀)) ((homLiftWalkDown31 (D₀) w).map (j₀))
          (by simpa only [deg_map,homLiftWalkDown_deg31] using h)) := by
  let vUp := v.map (jUp)
  let wUp := w.map (jUp)
  let vOld := (homLiftWalkDown31 (D₀) v).map (j₀)
  let wOld := (homLiftWalkDown31 (D₀) w).map (j₀)
  have hv : vUp.deg+r=v.deg+r := by simp only [vUp,deg_map]
  have hw : wUp.deg+s=w.deg+s := by simp only [wUp,deg_map]
  have hv₀ : vOld.deg+r=v.deg+r := by simp only [vOld,deg_map,homLiftWalkDown_deg31]
  have hw₀ : wOld.deg+s=w.deg+s := by simp only [wOld,deg_map,homLiftWalkDown_deg31]
  have e : (v.deg+r)+(w.deg+s)=n := by omega
  have hUp : vUp.deg+wUp.deg+(r+s)=n := by simpa only [vUp,wUp,deg_map] using h
  have hOld : vOld.deg+wOld.deg+(r+s)=n := by
    simpa only [vOld,wOld,deg_map,homLiftWalkDown_deg31] using h
  change auditCupPiece (rawCoeff31 ((homLiftActualWalkCochain31 (G) f).val))
    (rawCoeff31 ((homLiftActualWalkCochain31 (G) g).val)) vUp wUp hUp =
      componentEquiv ((D₀).hom x z) n (auditCupPiece (rawCoeff31 f.val) (rawCoeff31 g.val) vOld wOld hOld)
  rw [actualCupPiece_at_grades31 (liftTable (G)) _ _ vUp wUp hUp hv hw e,
    actualCupPiece_at_grades31 (G) _ _ vOld wOld hOld hv₀ hw₀ e,
    originalResidueRightCupCoefficient31 S f v hv hv₀,
    originalResidueRightCupCoefficient31 S g w hw hw₀,
    liftTable_m_up (G) (a:=.inr x) (b:=.inr y) (c:=.inr z) e,
    homLiftComponent_twist31]
  have hd : vUp.deg = vOld.deg := by simp only [vUp,vOld,deg_map,homLiftWalkDown_deg31]
  rw [hd]

#print axioms originalResidueGraphRightCupPiece_up31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
