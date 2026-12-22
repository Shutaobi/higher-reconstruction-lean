import HigherReconstruction.PeifferMatlisSocle
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Full algebraic dual of an arbitrary m-torsion module

For each n we construct an R-linear lift valid on the submodule killed by mⁿ.
Injectivity of E extends each socle-valued correction. Uniqueness on each
layer then glues these maps without assuming finite generation of N.
-/
noncomputable section
namespace HigherReconstruction.Matlis
universe u
variable {k R N E : Type u} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]
  [AddCommGroup E] [Module k E] [Module R E] [IsScalarTower k R E]
  {I : Ideal R}


theorem Residue.of_surjective (h : Function.Surjective (algebraMap k (R ⧸ I))) : Residue k I := by
  intro a
  obtain ⟨c,hc⟩ := h (Ideal.Quotient.mk I a)
  change Ideal.Quotient.mk I (algebraMap k R c) = Ideal.Quotient.mk I a at hc
  exact ⟨c,Ideal.Quotient.eq.mp hc.symm⟩

namespace Seed
variable (s : Seed k I E) (res : Residue k I)

include res in
omit [Module k N] [IsScalarTower k R N] in
theorem vanish (f : N →ₗ[R] E) (n : ℕ)
    (eq : ∀ x ∈ layer I N n, s.ell (f x) = 0) : ∀ x ∈ layer I N n, f x = 0 := by
  induction n with
  | zero =>
    intro x hx
    rw [layer_zero hx,map_zero]
  | succ n ih =>
    have old := ih (fun x hx => eq x (layer_mono I N (Nat.le_succ n) hx))
    intro x hx
    apply s.detects res _ (eq x hx)
    intro a ha
    rw [← map_smul]
    exact old _ (layer_succ hx ha)

include res in
omit [Module k N] [IsScalarTower k R N] in
theorem equal (f g : N →ₗ[R] E) (n : ℕ)
    (eq : ∀ x ∈ layer I N n, s.ell (f x) = s.ell (g x))
    (x : N) (hx : x ∈ layer I N n) : f x = g x := by
  apply sub_eq_zero.mp
  exact s.vanish res (f-g) n
    (fun t ht => by rw [LinearMap.sub_apply,map_sub,eq t ht,sub_self]) x hx

include res in
def correction (n : ℕ) (d : N →ₗ[k] k) (zero : ∀ x ∈ layer I N n, d x = 0) :
    layer I N (n+1) →ₗ[R] E where
  toFun x := d x.val • s.z
  map_add' x y := by
    change d (x.val+y.val) • s.z = _
    rw [map_add,add_smul]
  map_smul' a x := by
    obtain ⟨c,hc⟩ := res a
    have hd := zero _ (layer_succ x.property hc)
    have hz := s.ann _ hc
    rw [sub_smul,IsScalarTower.algebraMap_smul,map_sub,map_smul d c,sub_eq_zero] at hd
    rw [sub_smul,IsScalarTower.algebraMap_smul,sub_eq_zero] at hz
    change d (a • x.val) • s.z = a • (d x.val • s.z)
    rw [hd,smul_eq_mul,mul_smul,smul_comm a (d x.val),hz,smul_comm c (d x.val)]

variable [Module.Injective R E]

include res in
theorem approximate (l : N →ₗ[k] k) (n : ℕ) :
    ∃ f : N →ₗ[R] E, ∀ x ∈ layer I N n, s.ell (f x) = l x := by
  induction n with
  | zero =>
    refine ⟨0,?_⟩
    intro x hx
    rw [layer_zero hx,map_zero,map_zero,map_zero]
  | succ n ih =>
    obtain ⟨f,hf⟩ := ih
    let d := l - s.ell.comp (f.restrictScalars k)
    have h (x) (hx : x ∈ layer I N n) : d x = 0 := sub_eq_zero.mpr (hf x hx).symm
    obtain ⟨g,hg⟩ := Module.Injective.out (layer I N (n+1)).subtype
      Subtype.val_injective (s.correction res n d h)
    refine ⟨g+f,?_⟩
    intro x hx
    have a : g x = d x • s.z := hg ⟨x,hx⟩
    rw [LinearMap.add_apply,a,map_add,map_smul,s.ell_z,smul_eq_mul,mul_one]
    exact sub_add_cancel (l x) (s.ell (f x))

variable (tor : Torsion I N)

def post : (N →ₗ[R] E) →ₗ[k] (N →ₗ[k] k) where
  toFun f := s.ell.comp (f.restrictScalars k)
  map_add' f g := LinearMap.ext (fun x => map_add s.ell (f x) (g x))
  map_smul' r f := LinearMap.ext (fun x => map_smul s.ell r (f x))

omit [Module.Injective R E] in
theorem post_apply (f : N →ₗ[R] E) (x : N) : s.post f x = s.ell (f x) := rfl

include res tor in
omit [Module.Injective R E] in
theorem mono : Function.Injective (s.post (N:=N)) := by
  intro f g e
  apply LinearMap.ext
  intro x
  obtain ⟨n,hx⟩ := tor x
  exact s.equal res f g n (fun y _ => DFunLike.congr_fun e y) x hx

include res tor in
theorem onto : Function.Surjective (s.post (N:=N)) := by
  intro l
  choose f hf using s.approximate res l
  choose level hl using tor
  let F : N → E := fun x => f (level x) x
  have agree (x : N) (n : ℕ) (hx : x ∈ layer I N n) : F x = f n x := by
    apply s.equal res _ _ (min (level x) n) _ _
      (by rcases le_total (level x) n with h|h
          · rw [min_eq_left h]; exact hl x
          · rw [min_eq_right h]; exact hx)
    intro y hy
    exact (hf _ _ (layer_mono I N (min_le_left _ _) hy)).trans
      (hf _ _ (layer_mono I N (min_le_right _ _) hy)).symm
  let G : N →ₗ[R] E := {
    toFun := F
    map_add' := by
      intro x y
      let n := max (level x) (level y)
      have hx : x ∈ layer I N n := layer_mono I N (le_max_left _ _) (hl x)
      have hy : y ∈ layer I N n := layer_mono I N (le_max_right _ _) (hl y)
      rw [agree _ n ((layer I N n).add_mem hx hy),agree _ n hx,agree _ n hy,map_add]
    map_smul' := by
      intro a x
      change F (a • x) = a • F x
      rw [agree _ _ ((layer I N (level x)).smul_mem a (hl x)),map_smul] }
  exact ⟨G,LinearMap.ext (fun x => hf (level x) x (hl x))⟩

def comparison (res : Residue k I) (tor : Torsion I N) :
    (N →ₗ[R] E) ≃ₗ[k] (N →ₗ[k] k) :=
  LinearEquiv.ofBijective s.post ⟨s.mono res tor,s.onto res tor⟩

theorem comparison_natural {N' : Type u} [AddCommGroup N'] [Module k N'] [Module R N']
    [IsScalarTower k R N'] (res : Residue k I) (tor : Torsion I N) (tor' : Torsion I N')
    (a : N →ₗ[R] N') (f : N' →ₗ[R] E) :
    s.comparison res tor (f.comp a) = (s.comparison res tor' f).comp (a.restrictScalars k) := rfl

#print axioms comparison_natural
#print axioms vanish
#print axioms approximate
#print axioms comparison
end Seed
end HigherReconstruction.Matlis

