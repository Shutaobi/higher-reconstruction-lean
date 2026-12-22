import HigherReconstruction.DiagonalBRTVSelectedCommonCohScalarOriginalRead31

/-!
The actual R-scalar endomorphisms of the PV source coker have
strictly multiplicative closed representatives in the original S:
use the residue coefficient times the identity at this very mark.
Their cohomology classes are the same ordinary scalar maps, by the
previous exact localization comparison. No statement about arbitrary
endomorphisms or the existence of a general strict comparison is made.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian MvPowerSeries PointRecovery PointRecovery.Morita
open DiagonalClasses (cycles cls)
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
variable (hb : DiagonalMixed.Splits F b)
local notation "C₀" => s.cokernel (point hb)
local notation "𝔪" => IsLocalRing.maximalIdeal R

def originalResidueRead31 : R →+* k :=
  (s.residueIso h).toRingHom.comp (Ideal.Quotient.mk 𝔪)

omit [Fintype I] in
theorem originalResidueRead_sub_mem31 (r : R) :
    r - algebraMap k R (originalResidueRead31 s h r) ∈ 𝔪 := by
  let c := originalResidueRead31 s h r
  have e : Ideal.Quotient.mk 𝔪 (algebraMap k R c) = Ideal.Quotient.mk 𝔪 r := by
    apply (s.residueIso h).injective
    change (s.residueIso h) (algebraMap k (R ⧸ 𝔪) c) = c
    exact (s.residueIso h).commutes c
  apply (Ideal.Quotient.eq_zero_iff_mem).mp
  rw [map_sub, e, sub_self]

variable (S : Singularity k R)
local notation "a₀" => S.coh.atModule C₀
local notation "D₀" => S.model.dg.hom a₀ a₀

def selectedOriginalScalarCycle31 (r : R) : cycles (D₀) 0 :=
  originalResidueRead31 s h r • ⟨S.model.dg.id a₀,S.model.dg.closed a₀⟩

theorem selectedOriginalScalarCycle_one31 :
    (selectedOriginalScalarCycle31 s h hb S 1).val = S.model.dg.id a₀ := by
  change originalResidueRead31 s h 1 • S.model.dg.id a₀ = _
  rw [map_one, one_smul]

theorem selectedOriginalScalarCycle_mul31 (r t : R) :
    (selectedOriginalScalarCycle31 s h hb S (r*t)).val =
      S.model.dg.m (a:=a₀) (b:=a₀) (c:=a₀) (zero_add (0:ℤ))
        (selectedOriginalScalarCycle31 s h hb S r).val
        (selectedOriginalScalarCycle31 s h hb S t).val := by
  change originalResidueRead31 s h (r*t) • S.model.dg.id a₀ =
    S.model.dg.m (zero_add (0:ℤ))
      (originalResidueRead31 s h r • S.model.dg.id a₀)
      (originalResidueRead31 s h t • S.model.dg.id a₀)
  rw [map_mul, map_smul, LinearMap.smul_apply, ((S.model.dg).unit
    (originalResidueRead31 s h t • S.model.dg.id a₀)).1, smul_smul]

theorem selectedOriginalScalarCycle_class31 (pv : Koszul s S)
    (params : Parameters k I) (hF : F ≠ 0) (r : R) :
    cls (D₀) 0 (selectedOriginalScalarCycle31 s h hb S r) =
      S.coh.fromMap (M:=C₀) (N:=C₀) (originalCohScalar31 C₀ r) := by
  let c := originalResidueRead31 s h r
  let id₀ : (C₀).M →ₗ[R] (C₀).M := LinearMap.id
  have h0 := selectedCommonCoh_originalScalar_mem_max31 s h hb S pv params hF
    (r-algebraMap k R c) (originalResidueRead_sub_mem31 s h r)
  change S.coh.fromMap (M:=C₀) (N:=C₀) ((r-algebraMap k R c) • id₀) = 0 at h0
  rw [sub_smul, map_sub, sub_eq_zero] at h0
  let z : cycles (D₀) 0 := ⟨S.model.dg.id a₀,S.model.dg.closed a₀⟩
  calc
    _ = c • S.model.dg.ident a₀ := map_smul (cls (D₀) 0) c z
    _ = S.coh.fromMap (M:=C₀) (N:=C₀) ((algebraMap k R c) • id₀) :=
      ((S.coh.scalar (M:=C₀) (N:=C₀) c id₀).trans
        (congrArg (fun x => c • x) (S.coh.one C₀))).symm
    _ = _ := h0.symm

#print axioms originalResidueRead_sub_mem31
#print axioms selectedOriginalScalarCycle_one31
#print axioms selectedOriginalScalarCycle_mul31
#print axioms selectedOriginalScalarCycle_class31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
