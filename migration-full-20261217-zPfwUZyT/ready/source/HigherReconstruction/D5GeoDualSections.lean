import HigherReconstruction.D5GeoDuality
import HigherReconstruction.D5GeoVertexGlobal

/-!
# Duality on the actual subalgebra and its vertex summands

In the statements indexed by ℕ, index n denotes positive degree n+1.
Functoriality of Ext on a split pair is kept explicit; neither summand
vanishing nor reflexivity of a summand is assumed.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Cech
universe u
variable {R P Γ : Type u} [CommRing R] [Ring P] [Algebra R P]
  [Ring Γ] [Algebra R Γ]
  {M : ℕ → Type u} [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)]
  {i : Γ →ₐ[R] P} {d₀ : P →ₗ[R] M 0} {d : ∀ n, M n →ₗ[R] M (n+1)}

theorem sections (h : Augmented i.toLinearMap d₀ d) :
    Augmented i.range.val.toLinearMap d₀ d := by
  refine ⟨fun x y h => Subtype.ext h,?_,h.one,h.higher⟩
  intro z
  rw [h.zero]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨i.rangeRestrict x,rfl⟩
  · rintro ⟨x,rfl⟩
    exact x.property

variable [Module.Finite R i.range] {ExtPositive : ℕ → Type*}
  {F : Trace.Frame R P} {G : ∀ n, Trace.Frame R (M n)}
  (h : Augmented i.toLinearMap d₀ d) (du : Trace.ProperDuality F G i.range ExtPositive d₀ d)

include h du

theorem reflexive : Module.IsReflexive R i.range :=
  Trace.global_reflexive du (sections h)

theorem summand {V : Type u} [AddCommGroup V] [Module R V] (j : V →ₗ[R] i.range)
    (p : i.range →ₗ[R] V) (hp : p.comp j = LinearMap.id) :
    Module.Finite R V ∧ Module.IsReflexive R V := by
  letI := reflexive h du
  exact ⟨Module.Finite.of_surjective p (fun x => ⟨j x,DFunLike.congr_fun hp x⟩),
    Module.IsReflexive.of_split j p hp⟩

omit [Module.Finite R i.range] in
theorem summand_positive {ExtV : ℕ → Type*}
    (jStar : ∀ n, ExtPositive n → ExtV n) (pStar : ∀ n, ExtV n → ExtPositive n)
    (hcomp : ∀ n, Function.LeftInverse (jStar n) (pStar n)) (n : ℕ) :
    Subsingleton (ExtV n) := by
  haveI := Trace.higher_vanish du (sections h) n
  exact ⟨fun x y => (hcomp n).injective (Subsingleton.elim _ _)⟩

end Cech

namespace Local
universe u
variable {R P T : Type u} [CommRing R] [Ring P] [Algebra R P] [AddCommGroup T] [Module R T]
  (u : P →ₐ[R] Module.End R (R × T))

def evaluate : P →ₗ[R] R × T :=
  (LinearMap.applyₗ (R:=R) (M:=R × T) (M₂:=R × T) ((1,0) : R × T)).comp u.toLinearMap

theorem evaluate_apply (x : P) : evaluate u x = u x (1,0) := rfl

theorem column_split (j : (R × T) →ₗ[R] P) (hj : ∀ t, u (j t) (1,0) = t) :
    (evaluate u).comp j = LinearMap.id :=
  LinearMap.ext hj

end Local

end HigherReconstruction.D5Contact.Formal.Geometry
