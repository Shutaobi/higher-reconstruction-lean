import HigherReconstruction.HRMarkedCFRealFaceOuterGround31

/-! Construct the actual original CF product-face label packet from
its consecutive ground interval, without assuming analytics. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open scoped Classical
open Motion.Stokes.Configuration
open FaceCensus
variable {b m : ℕ} {G : Codim b m} (F : RealFace G)
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 135000

def cfOutsideGroundChange31 :
    CFGroundOutside31 m F.before F.grounds.card ≃ {j : Fin m // j ∉ F.grounds} where
  toFun j := ⟨j.val,fun h => j.property ((F.interval _).mp h)⟩
  invFun j := ⟨j.val,fun h => j.property ((F.interval _).mpr h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

def cfRealFaceOuterGroundEquiv31 :
    Fin (m-F.grounds.card+1) ≃ Option {j : Fin m // j ∉ F.grounds} :=
  (cfOuterGroundEquiv31 F.prefix_bound).trans (Equiv.optionCongr (cfOutsideGroundChange31 F))

theorem cfRealFaceOuter_mark31 (i : Fin (m-F.grounds.card+1)) :
    cfRealFaceOuterGroundEquiv31 F i = none ↔ i.val = F.before := by
  have unmap (p : Option (CFGroundOutside31 m F.before F.grounds.card)) :
      Option.map (cfOutsideGroundChange31 F) p = none ↔ p = none := by
    cases p <;> simp
  exact (unmap (cfOuterGround31 F.prefix_bound i)).trans (cfOuterGround_mark31 F.prefix_bound i)

theorem cfRealFaceOuter_order31 {i j : Fin (m-F.grounds.card+1)} (ij : i<j)
    {p q : {a : Fin m // a ∉ F.grounds}}
    (hp : cfRealFaceOuterGroundEquiv31 F i = some p)
    (hq : cfRealFaceOuterGroundEquiv31 F j = some q) : p.val < q.val := by
  have pull (l : Fin (m-F.grounds.card+1)) (t : {a : Fin m // a ∉ F.grounds})
      (h : cfRealFaceOuterGroundEquiv31 F l = some t) :
      cfOuterGround31 F.prefix_bound l = some ((cfOutsideGroundChange31 F).symm t) := by
    apply (Equiv.optionCongr (cfOutsideGroundChange31 F)).injective
    change cfRealFaceOuterGroundEquiv31 F l =
      some ((cfOutsideGroundChange31 F) ((cfOutsideGroundChange31 F).symm t))
    rw [Equiv.apply_symm_apply]
    exact h
  exact cfOuterGround_order31 F.prefix_bound ij (pull i p hp) (pull j q hq)

def cfOutsideAirEquiv31 :
    Fin (b+1-F.aerials.card) ≃ {i : Fin (b+1) // i ∉ F.aerials} := by
  have hcard : F.aerialsᶜ.card = b+1-F.aerials.card := by
    rw [Finset.card_compl,Fintype.card_fin]
  exact ((F.aerialsᶜ).orderIsoOfFin hcard).toEquiv.trans
    { toFun := fun i => ⟨i.val,Finset.mem_compl.mp i.property⟩
      invFun := fun i => ⟨i.val,Finset.mem_compl.mpr i.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

def cfActualRealFaceLabels31 : F.Labels where
  ia := (F.aerials.orderIsoOfFin rfl).toEquiv
  ig := (F.grounds.orderIsoOfFin rfl).toEquiv
  oa := cfOutsideAirEquiv31 F
  og := cfRealFaceOuterGroundEquiv31 F
  inner_order := fun _ _ h => (F.grounds.orderIsoOfFin rfl).strictMono h
  outer_order := fun _ _ ij _ _ hp hq => cfRealFaceOuter_order31 F ij hp hq
  marked := cfRealFaceOuter_mark31 F

#print axioms cfRealFaceOuter_mark31
#print axioms cfRealFaceOuter_order31
#print axioms cfActualRealFaceLabels31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
