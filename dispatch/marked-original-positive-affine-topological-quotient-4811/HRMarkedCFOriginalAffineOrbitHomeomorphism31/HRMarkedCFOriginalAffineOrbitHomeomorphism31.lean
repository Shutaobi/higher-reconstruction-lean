import HigherReconstruction.HRMarkedCFOriginalAffineOrbitQuotient31
import HigherReconstruction.HRMarkedCFRealActualPositiveCollarHomeomorph31

/-! Topology of the same actual positive-affine orbit quotient.
The original normalized open CF chart is homeomorphic to this
quotient, by continuous normalization and the literal section.
This identifies the open domain; no compactification is introduced. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open scoped Topology Classical
universe z u
variable {K : Type z} [Field K] [LinearOrder K] [TopologicalSpace K] {b m : ℕ}

def cfConfPlusTopology31 : TopologicalSpace (CFConfPlus31 K b m) :=
  TopologicalSpace.induced (fun U : CFConfPlus31 K b m => (U.air,U.real)) inferInstance

instance cfConfPlusTopologicalSpace31 : TopologicalSpace (CFConfPlus31 K b m) :=
  cfConfPlusTopology31

theorem cfConfPlusCoords_continuous31 :
    Continuous (fun U : CFConfPlus31 K b m => (U.air,U.real)) :=
  continuous_induced_dom

theorem cfConfPlusAir_continuous31 (i : Fin (b+1)) :
    Continuous (fun U : CFConfPlus31 K b m => U.air i) :=
  (continuous_apply i).comp (continuous_fst.comp cfConfPlusCoords_continuous31)

theorem cfConfPlusReal_continuous31 (i : Fin m) :
    Continuous (fun U : CFConfPlus31 K b m => U.real i) :=
  (continuous_apply i).comp (continuous_snd.comp cfConfPlusCoords_continuous31)

theorem cfOriginalOpenChartAerial_continuous31 (i : Fin (b+1)) :
    Continuous (fun x : OpenChart K b m => aerial x.val i) := by
  cases i using Fin.cases with
  | zero => exact continuous_const
  | succ i =>
    exact ((continuous_apply (.inl (i,false) : Slot b m)).comp continuous_subtype_val).prodMk
      ((continuous_apply (.inl (i,true) : Slot b m)).comp continuous_subtype_val)

variable [IsStrictOrderedRing K] [IsTopologicalRing K] [ContinuousInv₀ K]

theorem cfNormalizeAffine_continuous31 :
    Continuous (cfNormalizeAffine31 (K:=K) (b:=b) (m:=m)) := by
  apply continuous_induced_rng.mpr
  change Continuous (cfNormalizeAffineRaw31 (K:=K) (b:=b) (m:=m))
  apply continuous_pi
  intro v
  have h₀ := cfConfPlusAir_continuous31 (K:=K) (b:=b) (m:=m) 0
  have hn (U : CFConfPlus31 K b m) : (U.air 0).2 ≠ 0 := ne_of_gt (U.positive 0)
  rcases v with ⟨i,v⟩ | i
  · have hi := cfConfPlusAir_continuous31 (K:=K) (b:=b) (m:=m) i.succ
    cases v
    · exact (hi.fst.sub h₀.fst).div h₀.snd hn
    · exact hi.snd.div h₀.snd hn
  · exact ((cfConfPlusReal_continuous31 (K:=K) (b:=b) i).sub h₀.fst).div h₀.snd hn

omit [ContinuousInv₀ K] in
theorem cfRestoreAffine_continuous31 (p : CFPositiveAffine31 K) :
    Continuous (cfRestoreAffine31 (b:=b) (m:=m) p) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun x : OpenChart K b m => ((cfRestoreAffine31 p x).air,(cfRestoreAffine31 p x).real))
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    have hi := cfOriginalOpenChartAerial_continuous31 (K:=K) (b:=b) (m:=m) i
    change Continuous (fun x : OpenChart K b m =>
      (p.val.1+p.val.2*(aerial x.val i).1,p.val.2*(aerial x.val i).2))
    exact (continuous_const.add (continuous_const.mul hi.fst)).prodMk (continuous_const.mul hi.snd)
  · apply continuous_pi
    intro i
    have hi := (continuous_apply (.inr i : Slot b m)).comp
      (continuous_subtype_val : Continuous (fun x : OpenChart K b m => x.val))
    exact continuous_const.add (continuous_const.mul hi)

def cfOriginalConfAffineOrbitHomeomorph31 :
    Quotient (cfOriginalConfAffineSetoid31 (K:=K) (b:=b) (m:=m)) ≃ₜ OpenChart K b m where
  toEquiv := cfOriginalConfAffineOrbitEquiv31
  continuous_toFun :=
    (cfNormalizeAffine_continuous31 (K:=K) (b:=b) (m:=m)).quotient_lift
      (s:=cfOriginalConfAffineSetoid31) (fun U V h => (cfOriginalConfAffineOrbit_iff31 U V).mp h)
  continuous_invFun :=
    (continuous_quotient_mk' (s:=cfOriginalConfAffineSetoid31 (K:=K) (b:=b) (m:=m))).comp
      (cfRestoreAffine_continuous31 (b:=b) (m:=m) ⟨(0,1),zero_lt_one⟩)

theorem cfOriginalConfAffineOrbitHomeomorph_read31 (U : CFConfPlus31 K b m) :
    cfOriginalConfAffineOrbitHomeomorph31
      (Quotient.mk (cfOriginalConfAffineSetoid31 (K:=K) (b:=b) (m:=m)) U) =
    cfNormalizeAffine31 U := rfl

theorem cfOriginalConfNormalized_dense31 {Y : Type u} [TopologicalSpace Y]
    (j : Quotient (cfOriginalConfAffineSetoid31 (K:=K) (b:=b) (m:=m)) → Y)
    (h : DenseRange j) :
    DenseRange (j ∘ (cfOriginalConfAffineOrbitHomeomorph31 (K:=K) (b:=b) (m:=m)).symm) := by
  let e := cfOriginalConfAffineOrbitHomeomorph31 (K:=K) (b:=b) (m:=m)
  apply Dense.mono _ h
  rintro _ ⟨x,rfl⟩
  exact ⟨e x,congrArg j (e.symm_apply_apply x)⟩

#print axioms cfConfPlusCoords_continuous31
#print axioms cfOriginalOpenChartAerial_continuous31
#print axioms cfNormalizeAffine_continuous31
#print axioms cfRestoreAffine_continuous31
#print axioms cfOriginalConfAffineOrbitHomeomorph_read31
#print axioms cfOriginalConfNormalized_dense31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
