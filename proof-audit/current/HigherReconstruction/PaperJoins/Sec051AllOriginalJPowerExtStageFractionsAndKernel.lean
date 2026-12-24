import HigherReconstruction.PaperJoins.Sec051ActualExtStageRepresentativeFractions
import HigherReconstruction.PaperJoins.Sec051ActualCechAllClassesAndPrincipalExtCoboundaries

/- Uncompiled. On the *already compiled* extStageLayer51 of the original
R-algebra centre: all Cech classes come from its literal J^n domains;
its zero criterion is eventual equality of two literal Z-linear maps on
J^(n+r), one the given transition and one an honest degree-zero boundary.
The distinction between this result and the remaining old categorical Ext
comparison is intentional. No regularity of tau on Z or N. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt
open HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport
universe u
variable {R Z N : Type u} [CommRing R] [CommRing Z] [Algebra R Z]
  [AddCommGroup N] [Module R N] [Module Z N] [IsScalarTower R Z N]

private abbrev princ (y : Z) : Ideal Z := Ideal.span ({y} : Set Z)

private theorem powerRangeEq51 (y : Z) (i : ℕ) :
    ((princ y)^i : Ideal Z) = LinearMap.range (den y i) := by
  change (Ideal.span ({y} : Set Z)) ^ i = _
  rw [Ideal.span_singleton_pow]
  ext x
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a,?_⟩
    change y^i * a = x
    simpa only [mul_comm (y^i) a] using ha
  · rintro ⟨a,ha⟩
    refine ⟨a,?_⟩
    change y^i * a = x at ha
    simpa only [mul_comm (y^i) a] using ha

private theorem coefPow (t : R) (i : ℕ) (x : N) :
    (algebraMap R Z t)^i • x = t^i • x := by
  rw [←map_pow (algebraMap R Z) t i, IsScalarTower.algebraMap_smul]

theorem everyOriginalCechClassHasActualExtStage51 [IsNoetherianRing Z]
    (t : R) (z : Loc.H t N) :
    let τ := algebraMap R Z t
    let J := Ideal.span ({τ} : Set Z)
    ∃ (i : ℕ) (L : ↥(J^i) →ₗ[Z] N),
      Loc.ExtStage.extStageLayer51 t J (Ideal.mem_span_singleton_self τ) i L = z := by
  let τ := algebraMap R Z t
  let J := princ τ
  have ht : τ ∈ J := Ideal.mem_span_singleton_self τ
  obtain ⟨n,x,hx⟩ := Loc.rep t N z
  obtain ⟨s,hs⟩ := everyFractionHasSyzygyLift51 (B:=N) τ
  obtain ⟨L,hL⟩ := hs n x
  let inc : ↥(J^(s+n)) →ₗ[Z] LinearMap.range (den τ (s+n)) :=
    Submodule.inclusion (le_of_eq (powerRangeEq51 τ (s+n)))
  let e : ↥(J^(s+n)) := ⟨τ^(s+n),Ideal.pow_mem_pow ht (s+n)⟩
  have he : inc e = (LinearMap.rangeRestrict (den τ (s+n))) 1 := by
    apply Subtype.ext
    exact (mul_one _).symm
  refine ⟨s+n,L.comp inc,?_⟩
  change Loc.layer t N (s+n) (L (inc e))=z
  rw [he,hL 1,one_smul,coefPow (Z:=Z) t s,Nat.add_comm s n,←actualLayerShift51,hx]

theorem originalExtStageZeroIffActualTransitionIsRestriction51 (t : R) (n : ℕ) :
    let τ := algebraMap R Z t
    let J := Ideal.span ({τ} : Set Z)
    ∀ L : ↥(J^n) →ₗ[Z] N,
      Loc.ExtStage.extStageLayer51 t J (Ideal.mem_span_singleton_self τ) n L = 0 ↔
        ∃ (r : ℕ) (v : Z →ₗ[Z] N),
          L.comp (Submodule.inclusion (Ideal.pow_le_pow_right (I:=J) (Nat.le_add_right n r))) =
            v.comp (J^(n+r)).subtype := by
  let τ := algebraMap R Z t
  let J := princ τ
  have ht : τ ∈ J := Ideal.mem_span_singleton_self τ
  let gen (i : ℕ) : ↥(J^i) := ⟨τ^i,Ideal.pow_mem_pow ht i⟩
  let inc (r : ℕ) : ↥(J^(n+r)) →ₗ[Z] ↥(J^n) :=
    Submodule.inclusion (Ideal.pow_le_pow_right (I:=J) (Nat.le_add_right n r))
  have step (r : ℕ) : inc r (gen (n+r)) = τ^r • gen n := by
    apply Subtype.ext
    change τ^(n+r)=τ^r*τ^n
    rw [pow_add,mul_comm]
  change ∀ L : ↥(J^n) →ₗ[Z] N,
    Loc.layer t N n (L (gen n)) = 0 ↔
      ∃ (r : ℕ) (v : Z →ₗ[Z] N), L.comp (inc r) = v.comp (J^(n+r)).subtype
  intro L
  rw [actualLayerZeroEventually51]
  constructor
  · rintro ⟨r,y,hh⟩
    let v : Z →ₗ[Z] N := {
      toFun := fun a => a • y
      map_add' := fun a b => add_smul a b y
      map_smul' := fun a b => mul_smul a b y }
    refine ⟨r,v,?_⟩
    apply LinearMap.ext
    intro w
    have hw : w.val ∈ Ideal.span ({τ^(n+r)} : Set Z) := by
      rw [←Ideal.span_singleton_pow]
      exact w.property
    obtain ⟨a,ha⟩ := Ideal.mem_span_singleton'.mp hw
    have hwgen : w = a • gen (n+r) := by
      apply Subtype.ext
      exact ha.symm
    change L (inc r w) = w.val • y
    calc
      _ = a • (τ^r • L (gen n)) := by
        rw [hwgen,(inc r).map_smul,step,L.map_smul,L.map_smul]
      _ = a • (t^r • L (gen n)) := by rw [coefPow (Z:=Z) t r]
      _ = a • (t^r • (t^n • y)) := congrArg (fun k : N => a • k) hh
      _ = (a * τ^(n+r)) • y := by
        rw [mul_smul,coefPow (Z:=Z) t (n+r),Nat.add_comm n r,pow_add,mul_smul]
      _ = w.val • y := congrArg (fun c : Z => c • y) ha
  · rintro ⟨r,v,hv⟩
    have hvgen : v (τ^(n+r))=t^r • (t^n • v 1) := by
      calc
        _ = v ((τ^(n+r)) • (1:Z)) := by simp only [smul_eq_mul,mul_one]
        _ = τ^(n+r) • v 1 := v.map_smul _ _
        _ = _ := by rw [coefPow (Z:=Z) t (n+r),Nat.add_comm n r,pow_add,mul_smul]
    have h := LinearMap.congr_fun hv (gen (n+r))
    change L (inc r (gen (n+r)))=v (τ^(n+r)) at h
    rw [step,L.map_smul,coefPow (Z:=Z) t r,hvgen] at h
    exact ⟨r,v 1,h⟩

#print axioms everyOriginalCechClassHasActualExtStage51
#print axioms originalExtStageZeroIffActualTransitionIsRestriction51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt
end
