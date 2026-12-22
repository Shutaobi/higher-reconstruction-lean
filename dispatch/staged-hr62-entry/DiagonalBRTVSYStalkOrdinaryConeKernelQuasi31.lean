import HigherReconstruction.DiagonalBRTVSYStalkOrdinaryConeDegrees31
import HigherReconstruction.DiagonalBRTVNativePerfectPullback31

/-! For a surjective ordinary stalk map, the shifted stalk of its actual
kernel maps by a literal quasi-isomorphism into the actual cone. This
does not state that the kernel has a finite projective resolution. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.StalkBounded
open BoundedCoh CategoryTheory
open DiagonalTower (Chain Quasi)
universe u
variable {R : Type u} [CommRing R] {M N : Coh R}
variable (f : M.M →ₗ[R] N.M) (hFin : Module.Finite R (LinearMap.ker f))

def ordinaryKernelCoh31 : Coh R where
  M := LinearMap.ker f
  finite := hFin

def ordinaryKernelShift31 : BoundedCoh R where
  cochain := {
    X := fun i => (object (ordinaryKernelCoh31 f hFin)).cochain.X (i+1)
    d := fun _ => 0
    dd := by intro i x; rfl }
  finiteTerm i := (object (ordinaryKernelCoh31 f hFin)).finiteTerm (i+1)
  lower := -1
  upper := -1
  outside := by
    intro i h
    exact StalkComplex.nonzero_degree_trivial (ordinaryKernelCoh31 f hFin) (i+1) (by omega)

private def kernelConeIncludeAt31 (i : ℤ) :
    (ordinaryKernelShift31 f hFin).cochain.X i →ₗ[R] (ordinaryStalkCone31 f).cochain.X i := by
  let inc : (ordinaryKernelShift31 f hFin).cochain.X (-1) →ₗ[R]
      (ordinaryStalkCone31 f).cochain.X (-1) :=
    (LinearMap.ker ((ordinaryStalkCone31 f).cochain.d (-1))).subtype.comp
      (ordinaryStalkCone31_kernel f).symm.toLinearMap
  exact if h : i=(-1) then (castComponent (ordinaryStalkCone31 f) h.symm).comp
    (inc.comp (castComponent (ordinaryKernelShift31 f hFin) h)) else 0

private theorem kernelConeIncludeAt31_minusOne (x : LinearMap.ker f) :
    kernelConeIncludeAt31 f hFin (-1) x = ((ordinaryStalkCone31_kernel f).symm x).val := by
  rw [kernelConeIncludeAt31, dif_pos (rfl : (-1:ℤ)=(-1))]

private theorem kernelConeIncludeAt31_other (i : ℤ) (h : i ≠ -1)
    (x : (ordinaryKernelShift31 f hFin).cochain.X i) :
    kernelConeIncludeAt31 f hFin i x = 0 := by
  simp only [kernelConeIncludeAt31, dif_neg h, LinearMap.zero_apply]

def ordinaryKernelConeMap31 :
    Chain (ordinaryKernelShift31 f hFin).cochain (ordinaryStalkCone31 f).cochain where
  app := kernelConeIncludeAt31 f hFin
  comm i x := by
    change (ordinaryStalkCone31 f).cochain.d i (kernelConeIncludeAt31 f hFin i x) =
      kernelConeIncludeAt31 f hFin (i+1) 0
    rw [map_zero]
    by_cases h : i = -1
    · subst i
      rw [kernelConeIncludeAt31_minusOne f hFin]
      exact LinearMap.mem_ker.mp ((ordinaryStalkCone31_kernel f).symm x).property
    · rw [kernelConeIncludeAt31_other f hFin i h, map_zero]

theorem ordinaryKernelConeMap31_quasi (honto : Function.Surjective f) :
    Quasi (ordinaryKernelConeMap31 f hFin) := by
  constructor
  · intro n y hy
    by_cases hm : n+1 = -1
    · have hn : n = -2 := by omega
      subst n
      let z : LinearMap.ker ((ordinaryStalkCone31 f).cochain.d (-1)) :=
        ⟨y, LinearMap.mem_ker.mpr hy⟩
      let x : LinearMap.ker f := ordinaryStalkCone31_kernel f z
      refine ⟨(show (ordinaryKernelShift31 f hFin).cochain.X ((-2:ℤ)+1) from x), rfl, 0, ?_⟩
      change kernelConeIncludeAt31 f hFin (-1) x + (ordinaryStalkCone31 f).cochain.d (-2) 0 = y
      rw [kernelConeIncludeAt31_minusOne f hFin, map_zero, add_zero]
      exact congrArg (fun a : LinearMap.ker ((ordinaryStalkCone31 f).cochain.d (-1)) => a.val)
        ((ordinaryStalkCone31_kernel f).symm_apply_apply z)
    · by_cases h0 : n+1 = 0
      · have hn : n = -1 := by omega
        subst n
        obtain ⟨w,hw⟩ := (ordinaryStalkCone31_d_surjective_iff f).mpr honto y
        refine ⟨0, rfl, w, ?_⟩
        rw [map_zero, zero_add]
        exact hw
      · letI := ordinaryStalkCone31_outside f (n+1) hm h0
        refine ⟨0, rfl, 0, ?_⟩
        exact Subsingleton.elim _ _
  · intro n x _ hx
    by_cases hm : n+1 = -1
    · have hn : n = -2 := by omega
      subst n
      obtain ⟨w,hw⟩ := hx
      letI := ordinaryStalkCone31_outside f (-2) (by decide) (by decide)
      have hw0 : w = 0 := Subsingleton.elim _ _
      change (ordinaryStalkCone31 f).cochain.d (-2) w = kernelConeIncludeAt31 f hFin (-1) x at hw
      rw [hw0, map_zero, kernelConeIncludeAt31_minusOne f hFin] at hw
      have hs : (ordinaryStalkCone31_kernel f).symm x = 0 := Subtype.ext hw.symm
      have hx0 : x = (0 : LinearMap.ker f) :=
        (ordinaryStalkCone31_kernel f).symm.injective (hs.trans (map_zero _).symm)
      exact ⟨0, (map_zero _).trans hx0.symm⟩
    · have ho : n+1 < (ordinaryKernelShift31 f hFin).lower ∨
          (ordinaryKernelShift31 f hFin).upper < n+1 := by
        change n+1 < (-1:ℤ) ∨ (-1:ℤ) < n+1
        omega
      letI := (ordinaryKernelShift31 f hFin).outside (n+1) ho
      exact ⟨0, Subsingleton.elim _ _⟩

def ordinaryKernelConeDerivedIso31 (honto : Function.Surjective f) :
    (qAc R).obj (ordinaryKernelShift31 f hFin) ≅ (qAc R).obj (ordinaryStalkCone31 f) := by
  let g : ordinaryKernelShift31 f hFin ⟶ ordinaryStalkCone31 f := ordinaryKernelConeMap31 f hFin
  have hW : (quasiIso R) g := ordinaryKernelConeMap31_quasi f hFin honto
  letI : IsIso ((qAc R).map g) := qAc_inverts (R:=R) g hW
  exact asIso ((qAc R).map g)

theorem ordinaryStalkCone31_perfect_iff_kernelShift (honto : Function.Surjective f) :
    nativePerfectK31 R (ordinaryKernelShift31 f hFin) ↔
      nativePerfectK31 R (ordinaryStalkCone31 f) :=
  nativePerfectK31_iff_of_derivedIso (ordinaryKernelConeDerivedIso31 f hFin honto)

#print axioms ordinaryKernelCoh31
#print axioms ordinaryKernelShift31
#print axioms ordinaryKernelConeMap31
#print axioms ordinaryKernelConeMap31_quasi
#print axioms ordinaryKernelConeDerivedIso31
#print axioms ordinaryStalkCone31_perfect_iff_kernelShift
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.StalkBounded
end
