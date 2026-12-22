import HigherReconstruction.PeifferNodeOddEnd
import HigherReconstruction.PeifferNodeLocalBase

/-! # Basicness of the completed generator, before taking the quotient -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
universe u
variable {R X : Type u} [CommRing R] [AddCommGroup X] [Module R X]

/-- Indecomposable means that every linear product decomposition has
a trivial summand. The assertion is about actual modules. -/
def Indecomp (R X : Type u) [CommRing R] [AddCommGroup X] [Module R X] : Prop :=
  Nontrivial X ∧ ∀ (Y Z : Type u) [AddCommGroup Y] [Module R Y]
    [AddCommGroup Z] [Module R Z], (X ≃ₗ[R] Y × Z) → Subsingleton Y ∨ Subsingleton Z

theorem indecomp_of_idem [Nontrivial X]
    (h : ∀ f : Module.End R X, f*f=f → f=0 ∨ f=1) : Indecomp R X := by
  refine ⟨inferInstance,?_⟩
  intro Y Z _ _ _ _ t
  let f : Module.End R X := t.symm.toLinearMap.comp
    ((LinearMap.inl R Y Z).comp ((LinearMap.fst R Y Z).comp t.toLinearMap))
  have e (x : X) : t (f x) = ((t x).1,0) := t.apply_symm_apply _
  have eq : f*f=f := by
    apply LinearMap.ext
    intro x
    apply t.injective
    rw [Module.End.mul_apply,e,e]
  rcases h f eq with hz|ho
  · left
    have z (y : Y) : y = 0 := by
      have g := e (t.symm (y,0))
      rw [hz,LinearMap.zero_apply,map_zero,t.apply_symm_apply] at g
      exact (congrArg Prod.fst g).symm
    exact ⟨fun a b => (z a).trans (z b).symm⟩
  · right
    have z (y : Z) : y = 0 := by
      have g := e (t.symm (0,y))
      rw [ho,Module.End.one_apply,t.apply_symm_apply] at g
      exact congrArg Prod.snd g
    exact ⟨fun a b => (z a).trans (z b).symm⟩

theorem indecomp_of_scalar [IsDomain R] [Nontrivial X]
    (h : Function.Bijective (Algebra.ofId R (Module.End R X))) : Indecomp R X := by
  apply indecomp_of_idem
  intro f
  obtain ⟨x,rfl⟩ := h.2 f
  intro e
  rw [←map_mul] at e
  have z : x * (x-1) = 0 := by rw [mul_sub,h.1 e,mul_one,sub_self]
  rcases mul_eq_zero.mp z with hx|hx
  · left
    rw [hx,map_zero]
  · right
    rw [sub_eq_zero.mp hx,map_one]

theorem indecomp_self (R : Type u) [CommRing R] [IsDomain R] : Indecomp R R := by
  apply indecomp_of_scalar
  constructor
  · intro x y h
    have g := congrArg (fun f : Module.End R R => f 1) h
    change x*1=y*1 at g
    simpa only [mul_one] using g
  · intro f
    refine ⟨f 1,LinearMap.ext (fun x => ?_)⟩
    change f 1 * x = f x
    rw [mul_comm,←smul_eq_mul,← map_smul,smul_eq_mul,mul_one]

variable {k S : Type u} [Field k] [CommRing S] [Algebra k S] (r : Reflection k S)
def BasicChart : Prop :=
  Indecomp r.base r.base ∧ Indecomp r.base r.anti ∧
    IsEmpty (r.base ≃ₗ[r.base] r.anti) ∧ IsEmpty (FiniteQuotient.Corner r.base r.anti)

variable {r} [NeZero (2:k)]
theorem basic_of_axes [IsDomain r.base] (P : r.Axes) : BasicChart r := by
  haveI := Reflection.nonzero P
  exact ⟨indecomp_self _,indecomp_of_scalar
    ⟨Reflection.oddEnd_inj P, Reflection.oddEnd_surj P⟩,
    Reflection.distinct P,Reflection.no_free P⟩

theorem node_basic (k : Type u) [Field k] [NeZero (2:k)] :
    BasicChart (reflection k) := by
  haveI := fixed_domain k
  exact basic_of_axes (axes k)

#print axioms indecomp_of_idem
#print axioms node_basic
end HigherReconstruction.ResidueDual.Node
