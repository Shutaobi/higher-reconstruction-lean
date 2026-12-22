import HigherReconstruction.HRMarkedCFOriginalS2ActualLeibnizIndex31

/-! The actual ordered Type-(a) cluster consists of the original
inside aerials followed by the ordered inside grounds, on the same
original Labels used in the product integral. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels)

def cfOriginalS2ClusterLabel31 :
    ↥F.aerials ⊕ ↥F.grounds ≃ {v : Vertex b m // inside F.aerials F.grounds v} where
  toFun := Sum.elim (fun i => ⟨.inl i.val,i.property⟩) (fun i => ⟨.inr i.val,i.property⟩)
  invFun v := match v with
    | ⟨.inl i,hi⟩ => .inl ⟨i,hi⟩
    | ⟨.inr i,hi⟩ => .inr ⟨i,hi⟩
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with ⟨v,hv⟩; cases v <;> rfl

def cfOriginalS2ClusterFin31 :
    Fin (F.aerials.card+F.grounds.card) ≃ {v : Vertex b m // inside F.aerials F.grounds v} :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr L.ia L.ig)).trans (cfOriginalS2ClusterLabel31 F)

theorem cfOriginalS2ClusterFin_innerAerial31 (i : Fin F.aerials.card) :
    ((cfOriginalS2ClusterFin31 F L) (finSumFinEquiv (.inl i))).val =
      Sum.inl (L.ia i).val := by
  let ev := finSumFinEquiv (m:=F.aerials.card) (n:=F.grounds.card)
  exact congrArg (fun z => ((cfOriginalS2ClusterLabel31 F) ((Equiv.sumCongr L.ia L.ig) z)).val)
    (ev.symm_apply_apply (Sum.inl i))

theorem cfOriginalS2ClusterFin_innerGround31 (i : Fin F.grounds.card) :
    ((cfOriginalS2ClusterFin31 F L) (finSumFinEquiv (.inr i))).val =
      Sum.inr (L.ig i).val := by
  let ev := finSumFinEquiv (m:=F.aerials.card) (n:=F.grounds.card)
  exact congrArg (fun z => ((cfOriginalS2ClusterLabel31 F) ((Equiv.sumCongr L.ia L.ig) z)).val)
    (ev.symm_apply_apply (Sum.inr i))

#print axioms cfOriginalS2ClusterLabel31
#print axioms cfOriginalS2ClusterFin_innerAerial31
#print axioms cfOriginalS2ClusterFin_innerGround31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
