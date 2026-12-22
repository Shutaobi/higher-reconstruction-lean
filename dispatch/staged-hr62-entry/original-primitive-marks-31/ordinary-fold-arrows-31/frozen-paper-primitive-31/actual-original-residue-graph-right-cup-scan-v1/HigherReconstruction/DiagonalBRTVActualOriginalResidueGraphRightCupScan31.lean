import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphRightCupPiece31

/-! Sum just the literal cuts of the same right κ graph in the
existing auditCupScan. There is no new scan, product on classes,
or brace comparison here. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita TableHomLift31
open Table.Walk
universe u v t
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {x y z : S.supported.Obj} {r s n : ℤ}

private abbrev originalResidueRightCupScanSupport31 (S : Singularity k R) := S.supported.dg
local notation "D₀" => originalResidueRightCupScanSupport31 S
local notation "G" => originalResidueGraph31 S
local notation "F" => originalResidueFullSingleton31 S
local notation "j₀" => Table.Graph.right (F)
local notation "jUp" => Table.Graph.rightHomLift31 (F)

/-- The same proof-irrelevant prefix transport as in the private 1448 recursion. -/
private theorem rightCupScan_same_prefix31 {T : Type t} {L : Table.{u,v,t} k T}
    {x y z : T} {r s n : ℤ} (f : TermsAt L r) (g : TermsAt L s)
    (w : Table.Walk L x y) {v v' : Table.Walk L y z}
    {h : v.deg+w.deg+(r+s)=n} {h' : v'.deg+w.deg+(r+s)=n}
    (e : v = v') :
    auditCupScan f g v w h = auditCupScan f g v' w h' := by
  subst v'
  rfl

private theorem originalResidueRightCupScan_downNil31 (x : S.supported.Obj) :
    homLiftWalkDown31 (D₀) (Table.Walk.nil (L:=liftTable (D₀)) x) = .nil x := rfl

theorem originalResidueGraphRightCupScan_up31
    (f : multilinearTerms31 (G) r) (g : multilinearTerms31 (G) s)
    (v : Table.Walk (liftTable (D₀)) y z) (w : Table.Walk (liftTable (D₀)) x y)
    (h : v.deg+w.deg+(r+s)=n) :
    auditCupScan (rawCoeff31 ((homLiftActualWalkCochain31 (G) f).val))
        (rawCoeff31 ((homLiftActualWalkCochain31 (G) g).val))
        (v.map (jUp)) (w.map (jUp)) (by simpa only [deg_map] using h) =
      componentEquiv ((D₀).hom x z) n
        (auditCupScan (rawCoeff31 f.val) (rawCoeff31 g.val)
          ((homLiftWalkDown31 (D₀) v).map (j₀)) ((homLiftWalkDown31 (D₀) w).map (j₀))
          (by simpa only [deg_map,homLiftWalkDown_deg31] using h)) := by
  induction w with
  | nil =>
    exact originalResidueGraphRightCupPiece_up31 S f g v (.nil x) h
  | @cons d y p a w ih =>
    let vAdv := v.append (.cons a (.nil d))
    have hAdv : vAdv.deg+w.deg+(r+s)=n := by
      dsimp only [vAdv]
      rw [deg_append,deg_cons,deg_nil]
      change v.deg+(p-1+w.deg)+(r+s)=n at h
      omega
    let vUp := v.map (jUp)
    let wUp := w.map (jUp)
    let vOld := (homLiftWalkDown31 (D₀) v).map (j₀)
    let wOld := (homLiftWalkDown31 (D₀) w).map (j₀)
    let aUp := (jUp).push d y p a
    let aOld := (j₀).push d y p ((componentEquiv ((D₀).hom d y) p).symm a)
    let vUpAdv := vUp.append (.cons aUp (.nil (.inr d)))
    let vOldAdv := vOld.append (.cons aOld (.nil (.inr d)))
    have hvUp : vUpAdv = vAdv.map (jUp) := by
      simp only [vUpAdv,vUp,aUp,vAdv,map_append,map_cons,map_nil]
    have hvOld : ((homLiftWalkDown31 (D₀) vAdv).map (j₀)) = vOldAdv := by
      simp only [vAdv,vOldAdv,vOld,aOld,homLiftWalkDown_append31,homLiftWalkDown_cons31,
        originalResidueRightCupScan_downNil31,map_append,map_cons,map_nil]
    have hUp : vUp.deg+(p-1+wUp.deg)+(r+s)=n := by
      simpa only [vUp,wUp,deg_map,deg_cons] using h
    have hOld : vOld.deg+(p-1+wOld.deg)+(r+s)=n := by
      simpa only [vOld,wOld,deg_map,homLiftWalkDown_deg31,deg_cons] using h
    have hUpAdv : vUpAdv.deg+wUp.deg+(r+s)=n := by
      simpa only [hvUp,wUp,deg_map] using hAdv
    have hOldAdv : vOldAdv.deg+wOld.deg+(r+s)=n := by
      rw [← hvOld]
      simpa only [wOld,deg_map,homLiftWalkDown_deg31] using hAdv
    let fu := rawCoeff31 ((homLiftActualWalkCochain31 (G) f).val)
    let gu := rawCoeff31 ((homLiftActualWalkCochain31 (G) g).val)
    let fo := rawCoeff31 f.val
    let go := rawCoeff31 g.val
    let E : ((G).hom (.inr x) (.inr z)).X n → ((liftTable (G)).hom (.inr x) (.inr z)).X n :=
      fun b => componentEquiv ((D₀).hom x z) n b
    have h₁ := originalResidueGraphRightCupPiece_up31 S f g v (.cons a w) h
    change auditCupPiece fu gu vUp (.cons aUp wUp) hUp =
      E (auditCupPiece fo go vOld (.cons aOld wOld) hOld) at h₁
    have hUpAdv' : (vAdv.map (jUp)).deg+wUp.deg+(r+s)=n := by
      simpa only [wUp,deg_map] using hAdv
    have hOldAdv' : ((homLiftWalkDown31 (D₀) vAdv).map (j₀)).deg+wOld.deg+(r+s)=n := by
      simpa only [wOld,deg_map,homLiftWalkDown_deg31] using hAdv
    have h₂ : auditCupScan fu gu vUpAdv wUp hUpAdv =
        E (auditCupScan fo go vOldAdv wOld hOldAdv) :=
      (rightCupScan_same_prefix31 fu gu wUp (h:=hUpAdv) (h':=hUpAdv') hvUp).trans
        ((ih vAdv hAdv).trans (congrArg E
          (rightCupScan_same_prefix31 fo go wOld (h:=hOldAdv') (h':=hOldAdv) hvOld)))
    change auditCupPiece fu gu vUp (.cons aUp wUp) hUp + auditCupScan fu gu vUpAdv wUp hUpAdv =
      E (auditCupPiece fo go vOld (.cons aOld wOld) hOld + auditCupScan fo go vOldAdv wOld hOldAdv)
    exact (congrArg₂ (fun I J : ((liftTable (G)).hom (.inr x) (.inr z)).X n => I+J) h₁ h₂).trans
      (map_add (componentEquiv ((D₀).hom x z) n) _ _).symm

#print axioms originalResidueGraphRightCupScan_up31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
