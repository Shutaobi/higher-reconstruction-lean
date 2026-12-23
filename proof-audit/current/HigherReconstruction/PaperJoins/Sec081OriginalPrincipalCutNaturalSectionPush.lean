import HigherReconstruction.HAMod
import HigherReconstruction.GNGerm
import HigherReconstruction.GLTriple
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.Noetherian.Basic

/-! The actual t-cut of End, and lifting the given push on the same Cech range.
No flatness of the MCM module or of the disk inclusion is assumed. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
open IsLocalRing
universe u
variable {R : Type u} [CommRing R]
variable {M : Type u} [AddCommGroup M] [Module R M]

private def originalEndCutAction22 (t : R) :
    Module.End R M →ₗ[R] Module.End R (Mod t M) where
  toFun f := cut t f
  map_add' f g := by
    apply LinearMap.ext
    intro w
    obtain ⟨x,rfl⟩ := onto t M w
    change reduce t M (f x + g x) = reduce t M (f x) + reduce t M (g x)
    exact map_add _ _ _
  map_smul' r f := by
    apply LinearMap.ext
    intro w
    obtain ⟨x,rfl⟩ := onto t M w
    change reduce t M (r • f x) = r • reduce t M (f x)
    exact map_smul _ _ _

/-- The canonical reduction of an endomorphism, not the choice of an End comparison. -/
def originalEndResidueLambda22 (t : R) :
    Mod t (Module.End R M) →ₗ[R] Module.End R (Mod t M) :=
  (multiples t (Module.End R M)).liftQ (originalEndCutAction22 (M:=M) t) (by
    intro F hF
    obtain ⟨G,hG⟩ := hF
    change t • G = F at hG
    rw [LinearMap.mem_ker]
    apply LinearMap.ext
    intro w
    obtain ⟨x,rfl⟩ := onto t M w
    change reduce t M (F x) = 0
    rw [←hG]
    exact kill t (G x))

theorem originalEndResidueLambda_apply22 (t : R) (f : Module.End R M) (x : M) :
    originalEndResidueLambda22 t (reduce t _ f) (reduce t M x) = reduce t M (f x) := rfl

/-- A t-divisible-valued endomorphism divides R-linearly when t is regular on M. -/
private theorem originalLinearDivide22 (t : R) (ht : Regular t M) (f : Module.End R M)
    (h : ∀ x : M, ∃ y : M, t • y = f x) : ∃ g : Module.End R M, t • g = f := by
  choose g hg using h
  let G : Module.End R M :=
    { toFun := g
      map_add' := fun x y => by
        apply ht
        change t • g (x+y) = t • (g x+g y)
        calc
          _ = f (x+y) := hg _
          _ = f x + f y := f.map_add _ _
          _ = _ := by rw [smul_add, hg x, hg y]
      map_smul' := fun r x => by
        change g (r • x) = r • g x
        apply ht
        change t • g (r • x) = t • (r • g x)
        calc
          _ = f (r • x) := hg _
          _ = r • f x := f.map_smul _ _
          _ = _ := by rw [smul_comm t r (g x), hg x] }
  exact ⟨G,LinearMap.ext (fun x => hg x)⟩

theorem originalEndResidueLambda_injective22 (t : R) (ht : Regular t M) :
    Function.Injective (originalEndResidueLambda22 (M:=M) t) := by
  apply (injective_iff_map_eq_zero _).2
  intro w hw
  obtain ⟨f,rfl⟩ := onto t (Module.End R M) w
  apply (zero t f).2
  apply originalLinearDivide22 t ht f
  intro x
  apply (zero t (f x)).1
  exact DFunLike.congr_fun hw (reduce t M x)

private theorem originalPrincipalNakayamaZero22 [IsLocalRing R] {P : Type u}
    [AddCommGroup P] [Module R P] [Module.Finite R P] {t : R} (ht : t ∈ maximalIdeal R)
    (div : ∀ x : P, ∃ y : P, t • y = x) (x : P) : x = 0 := by
  have leH : (⊤ : Submodule R P) ≤ maximalIdeal R • (⊤ : Submodule R P) := by
    intro y _
    obtain ⟨v,rfl⟩ := div y
    exact Submodule.smul_mem_smul ht Submodule.mem_top
  obtain ⟨r,hr,hh⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul
    (maximalIdeal R) (⊤ : Submodule R P) Module.Finite.fg_top leH
  have hu : IsUnit (1-r) := (isUnit_or_isUnit_one_sub_self r).resolve_left hr
  apply hu.smul_bijective.1
  change (1-r) • x = (1-r) • (0:P)
  rw [sub_smul,one_smul,hh x Submodule.mem_top, sub_self,smul_zero]

private theorem originalLiftBijectiveCut22 [IsLocalRing R] [IsNoetherianRing R]
    {A P : Type u} [AddCommGroup A] [Module R A] [Module.Finite R A]
    [AddCommGroup P] [Module R P] [Module.Finite R P] (t : R) (ht : t ∈ maximalIdeal R)
    (q : A →ₗ[R] P) (reg : Regular t P) (b : Function.Bijective (cut t q)) :
    Function.Bijective q := by
  constructor
  · apply (injective_iff_map_eq_zero q).2
    intro a ha
    let L := LinearMap.ker q
    have dz (x : L) : ∃ y : L, t • y = x := by
      have zeroX : reduce t A x.val = 0 := b.1 (by
        calc
          cut t q (reduce t A x.val) = reduce t P (q x.val) := cut_apply t q _
          _ = 0 := by rw [show q x.val = 0 from x.property, map_zero]
          _ = cut t q 0 := (map_zero _).symm)
      obtain ⟨v,hv⟩ := (zero t x.val).1 zeroX
      have hk : q v = 0 := kills_zero t reg _ (by rw [←q.map_smul, hv]; exact x.property)
      exact ⟨⟨v,hk⟩,Subtype.ext hv⟩
    exact congrArg (fun v : L => v.val) (originalPrincipalNakayamaZero22 ht dz ⟨a,ha⟩)
  · let N := LinearMap.range q
    have dz (z : P ⧸ N) : ∃ y : P ⧸ N, t • y = z := by
      obtain ⟨w,rfl⟩ := N.mkQ_surjective z
      obtain ⟨z,hz⟩ := b.2 (reduce t P w)
      obtain ⟨a,rfl⟩ := onto t A z
      have eqw : reduce t P (q a) = reduce t P w := hz
      have hx : reduce t P (w - q a) = 0 := by rw [map_sub,eqw,sub_self]
      obtain ⟨v,hv⟩ := (zero t _).1 hx
      have hqa : N.mkQ (q a) = 0 := (Submodule.Quotient.mk_eq_zero N).2 ⟨a,rfl⟩
      refine ⟨N.mkQ v, ?_⟩
      calc
        t • N.mkQ v = N.mkQ (t • v) := (N.mkQ.map_smul t v).symm
        _ = N.mkQ (w - q a) := congrArg N.mkQ hv
        _ = N.mkQ w := by rw [map_sub,hqa,sub_zero]
    intro w
    exact (Submodule.Quotient.mk_eq_zero N).1 (originalPrincipalNakayamaZero22 ht dz (N.mkQ w))

/-- q₀ is the closed-surface isomorphism transported by the *actual* β_End and β_U.
The square is tested only on original a and x. The conclusion concerns exactly q. -/
theorem originalCechPushFromSurfaceEquiv22 [IsLocalRing R] [IsNoetherianRing R]
    {A : Type u} [Ring A] [Algebra R A] [Module.Finite R A] [Module.Finite R M]
    (t : R) (ht : t ∈ maximalIdeal R) (q : A →ₐ[R] Module.End R M) (reg : Regular t M)
    (q₀ : Mod t A ≃ₗ[R] Module.End R (Mod t M))
    (square : ∀ a x, q₀ (reduce t A a) (reduce t M x) = reduce t M (q a x)) :
    Function.Bijective q := by
  let lam := originalEndResidueLambda22 (M:=M) t
  let g := cut t q.toLinearMap
  have comp : lam.comp g = q₀.toLinearMap := by
    apply LinearMap.ext
    intro w
    obtain ⟨a,rfl⟩ := onto t A w
    apply LinearMap.ext
    intro z
    obtain ⟨x,rfl⟩ := onto t M z
    exact (square a x).symm
  have bx : Function.Bijective (lam.comp g) := by rw [comp]; exact q₀.bijective
  have hg : Function.Bijective g := by
    constructor
    · intro x y h
      exact bx.1 (congrArg lam h)
    · intro y
      obtain ⟨x,hx⟩ := bx.2 (lam y)
      exact ⟨x,originalEndResidueLambda_injective22 t reg hx⟩
  have regEnd : Regular t (Module.End R M) := by
    intro f h eq
    apply LinearMap.ext
    intro x
    exact reg (DFunLike.congr_fun eq x)
  exact originalLiftBijectiveCut22 t ht q.toLinearMap regEnd hg

#print axioms originalEndResidueLambda_injective22
#print axioms originalCechPushFromSurfaceEquiv22
end HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time

namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap
open GenericDoubleRoot Singular Affine Cech
open scoped TensorProduct
attribute [local instance] Disk.Ordered.scalars
  HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.local_ring
  HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.noeth
universe u
set_option maxRecDepth 6000
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 160000
variable {K : Type u} [Field K] [CharZero K] {c : K}

/-- Exactly the range of GNGerm.ProperGerm, not the unreduced algebra on Cartan space. -/
theorem originalGermSectionPushFromSameSurface22 {Λ E M : Type u}
    [Ring Λ] [Ring E] [Algebra (Surface c) Λ] [Algebra (Surface c) E]
    [AddCommGroup M] [Module (Local.BaseRing c) M] [Module.Finite (Local.BaseRing c) M]
    (i : Λ →ₐ[Surface c] E)
    [Module.Finite (Local.BaseRing c) (base (Local.BaseRing c) i).range]
    (q : (base (Local.BaseRing c) i).range →ₐ[Local.BaseRing c]
      Module.End (Local.BaseRing c) (Local.BaseRing c × M))
    (reg : Time.Regular (Local.time c) (Local.BaseRing c × M))
    (q₀ : Time.Mod (Local.time c) (base (Local.BaseRing c) i).range ≃ₗ[Local.BaseRing c]
      Module.End (Local.BaseRing c) (Time.Mod (Local.time c) (Local.BaseRing c × M)))
    (square : ∀ a x, q₀ (Time.reduce (Local.time c) _ a) (Time.reduce (Local.time c) _ x) =
      Time.reduce (Local.time c) _ (q a x)) : Function.Bijective q :=
  Time.originalCechPushFromSurfaceEquiv22 (Local.time c)
    (Local.in_maximal c (Local.time c) (by simp)) q reg q₀ square

#print axioms originalGermSectionPushFromSameSurface22
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap
end
