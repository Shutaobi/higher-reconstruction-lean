import HigherReconstruction.HHBCKWordsFinite
import HigherReconstruction.PeifferNCCRInput

/-! §5.3. A finite cover of the actual first negative cohomology,
transported to A by the action of the same degree-zero lifts. No AR,
residue pairing, Serre duality, or coefficient choices are needed for
the finite-generation step. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open HHPrimitive HHBarMap HHBarMap.DGSide COS Periodic
open PeifferLinear PeifferBridge TwoTerm ResidueDual
universe u
set_option maxHeartbeats 1800000
set_option maxRecDepth 6900
set_option synthInstance.maxHeartbeats 120000

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ) (T : Type u) [CommRing T] [Algebra T Λ]

def centralCycle (z : W.words.fragment.Z) :
    letI := W.words.coeffAction T
    LinearMap.ker (W.words.baseBoundary T) := by
  letI := W.words.coeffAction T
  exact ⟨W.words.π z.val,z.property⟩

theorem central_onto :
    letI := W.words.coeffAction T
    Function.Surjective (centralCycle W T) := by
  letI := W.words.coeffAction T
  rintro ⟨v,h⟩
  obtain ⟨w,rfl⟩ := W.words.fragment.π_surjective v
  exact ⟨⟨w,h⟩,rfl⟩

variable [Nontrivial W.words.fragment.H0]

def centralRead :
    letI := W.words.coeffAction T
    LinearMap.ker (W.words.baseBoundary T) →+ HHSemi.Cohom (presentation W) (-1) := by
  letI := W.words.coeffAction T
  exact {
    toFun := fun x => beta W ⟨x.val,x.property⟩
    map_zero' := (beta W).map_zero
    map_add' := fun x y => (beta W).map_add ⟨x.val,x.property⟩ ⟨y.val,y.property⟩ }

theorem centralRead_onto :
    letI := W.words.coeffAction T
    Function.Surjective (centralRead W T) := by
  letI := W.words.coeffAction T
  intro y
  obtain ⟨v,hv⟩ := (beta W).surjective y
  exact ⟨⟨v.val,v.property⟩,hv⟩

variable (h : HHSemi.Presents (presentation W))

theorem centralRead_smul (t : T) :
    letI := W.words.coeffAction T
    letI := h.leftModule (-1)
    ∀ z : LinearMap.ker (W.words.baseBoundary T),
      centralRead W T (t • z) =
        W.words.fragment.q (algebraMap T Λ t) • centralRead W T z := by
  letI := W.words.coeffAction T
  letI := h.leftModule (-1)
  intro u
  obtain ⟨z,rfl⟩ := central_onto W T u
  let a := algebraMap T Λ t
  have eq : (presentation W).π (rep0 W a).val = W.words.fragment.q a := aug_coeff W a
  have act := h.action (-1) (rep0 W a) (raw W z)
  have ea : HHSemi.cls (presentation W) (-1) (raw W (leftZ W a z)) =
      W.words.fragment.q a • HHSemi.cls (presentation W) (-1) (raw W z) :=
    (congrArg (HHSemi.cls (presentation W) (-1)) (raw_left W a z)).trans
      (act.symm.trans (congrArg (fun b => b • HHSemi.cls (presentation W) (-1) (raw W z)) eq))
  exact (beta_mk W (leftZ W a z)).trans (ea.trans
    (congrArg (fun y => W.words.fragment.q a • y) (beta_mk W z).symm))

variable [IsNoetherianRing T] [Module.Finite T Λ]

include T in
theorem minus_finite_direct : Module.Finite W.words.fragment.H0 (h.Graded (-1)) := by
  letI := W.words.coeffAction T
  letI := W.words.finite_cycles T
  letI := h.leftModule (-1)
  exact finite_of_cover (W.words.fragment.q.toRingHom.comp (algebraMap T Λ))
    (centralRead W T) (centralRead_onto W T) (centralRead_smul W T h)

include T in
theorem all_negative_direct (a : NCCR.Transfer (presentation W))
    {L : AlgebraDG k} (b : Booth (Adjoined.full W) L) (per : PeriodUnit L (-2))
    (i : ℤ) (hi : i < 0) :
    Module.Finite W.words.fragment.H0 (a.pres.Graded i) :=
  NCCR.finite a.pres (compare W b) per (minus_finite_direct W T a.pres) i hi.le

#print axioms centralCycle
#print axioms central_onto
#print axioms centralRead
#print axioms centralRead_onto
#print axioms centralRead_smul
#print axioms minus_finite_direct
#print axioms all_negative_direct
end HigherReconstruction.PeifferBar.Adjoined
end
