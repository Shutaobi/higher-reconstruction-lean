import HigherReconstruction.HRMarkedCFActualFactorSlotsExhaust31
import HigherReconstruction.HRMarkedCFOriginalS2FactorIncomingWords31

/-! List the original parent arcs in the factor-induced order, without
changing the original graph, endpoints or colour labels. This is an
honest enumeration of all original arcs, not a new factor graph. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)
set_option maxHeartbeats 1450000

def cfOriginalS2GroupedArcs31 : List ↥G.arcs :=
  ((cfActualFactorSlots31 (cfActualInnerFactor31 F L h).factor).map
      (fun i => (cfRealActualAxes31 F L h) (.inl i))) ++
  ((cfActualFactorSlots31 (cfActualOutsideFactor31 F L h).factor).map
      (fun i => (cfRealActualAxes31 F L h) (.inr i)))

theorem cfOriginalS2GroupedArcs_nodup31 : (cfOriginalS2GroupedArcs31 F L h).Nodup := by
  let E := cfRealActualAxes31 F L h
  apply List.nodup_append.mpr
  refine ⟨(cfActualFactorSlots_nodup31 _).map (fun _ _ e => Sum.inl.inj (E.injective e)),
    (cfActualFactorSlots_nodup31 _).map (fun _ _ e => Sum.inr.inj (E.injective e)),?_⟩
  intro a ha z hz haz
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
  exact Sum.noConfusion (E.injective haz)

theorem cfOriginalS2GroupedArcs_mem31 (a : ↥G.arcs) :
    a ∈ cfOriginalS2GroupedArcs31 F L h := by
  let E := cfRealActualAxes31 F L h
  obtain ⟨i,rfl⟩ := E.surjective a
  cases i with
  | inl j =>
    exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨j,cfActualFactorSlots_mem31 _ j,rfl⟩))
  | inr j =>
    exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨j,cfActualFactorSlots_mem31 _ j,rfl⟩))

def cfOriginalS2GroupedArcsGet31 : Fin (cfOriginalS2GroupedArcs31 F L h).length ≃ ↥G.arcs :=
  Equiv.ofBijective (cfOriginalS2GroupedArcs31 F L h).get
    ⟨List.nodup_iff_injective_get.mp (cfOriginalS2GroupedArcs_nodup31 F L h),
      fun a => List.mem_iff_get.mp (cfOriginalS2GroupedArcs_mem31 F L h a)⟩

theorem cfOriginalS2GroupedArcs_length31 : G.arcs.card = (cfOriginalS2GroupedArcs31 F L h).length := by
  simpa only [Fintype.card_coe,Fintype.card_fin] using
    Fintype.card_congr (cfOriginalS2GroupedArcsGet31 F L h).symm

def cfOriginalS2GroupedOrd31 : Fin G.arcs.card ≃ ↥G.arcs :=
  (finCongr (cfOriginalS2GroupedArcs_length31 F L h)).trans (cfOriginalS2GroupedArcsGet31 F L h)

theorem cfActualOfFn_castGet31 {A : Type} (l : List A) {n : ℕ} (hN : n=l.length) :
    List.ofFn (fun i : Fin n => l.get (Fin.cast hN i)) = l := by
  apply List.ext_get (by rw [List.length_ofFn,hN])
  intro i h1 h2
  simp only [List.get_eq_getElem,List.getElem_ofFn,Fin.coe_cast]

theorem cfOriginalS2GroupedArcs_ofFn31 :
    List.ofFn (cfOriginalS2GroupedOrd31 F L h) = cfOriginalS2GroupedArcs31 F L h :=
  cfActualOfFn_castGet31 _ (cfOriginalS2GroupedArcs_length31 F L h)

#print axioms cfOriginalS2GroupedArcs_nodup31
#print axioms cfOriginalS2GroupedArcs_mem31
#print axioms cfOriginalS2GroupedArcs_length31
#print axioms cfActualOfFn_castGet31
#print axioms cfOriginalS2GroupedArcs_ofFn31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
