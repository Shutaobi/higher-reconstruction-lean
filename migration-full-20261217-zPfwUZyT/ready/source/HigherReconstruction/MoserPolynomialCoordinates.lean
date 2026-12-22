import HigherReconstruction.MoserJetZariski

/-! Polynomial expressions on actual evaluation coordinates.
Closure under linear and bilinear operations will be applied to the
literal cut, substitution and action. -/

noncomputable section
namespace HigherReconstruction.Moser.AffineZariski

open Set MvPolynomial
variable {k I J A E F G : Type*} [Field k]

def Expression (c : A → I → k) (f : A → k) : Prop :=
  ∃ p : MvPolynomial I k, ∀ a, MvPolynomial.eval (c a) p = f a

namespace Expression
variable {c : A → I → k} {f g : A → k}

theorem const (x : k) : Expression c (fun _ => x) :=
  ⟨MvPolynomial.C x,fun _ => eval_C _⟩

theorem coord (i : I) : Expression c (fun a => c a i) :=
  ⟨MvPolynomial.X i,fun _ => eval_X _⟩

theorem add (hf : Expression c f) (hg : Expression c g) :
    Expression c (fun a => f a + g a) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p+q, fun a => by rw [map_add,hp,hq]⟩

theorem mul (hf : Expression c f) (hg : Expression c g) :
    Expression c (fun a => f a * g a) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p*q, fun a => by rw [map_mul,hp,hq]⟩

theorem sum {T : Type*} (S : Finset T) (u : T → A → k)
    (h : ∀ j ∈ S, Expression c (u j)) : Expression c (fun a => ∑ j ∈ S, u j a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using const (c:=c) 0
  | insert i S hi ih =>
      simp only [Finset.sum_insert hi]
      exact add (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Expression

variable [AddCommGroup E] [Module k E] [AddCommGroup F] [Module k F]
variable [AddCommGroup G] [Module k G]

def Expressed {T : Type*} (coord : E →ₗ[k] (T → k)) (c : A → I → k) (P : A → E) : Prop :=
  ∀ i, Expression c (fun a => coord (P a) i)

theorem decode_coordinates {T : Type*} [Fintype T] {coord : E →ₗ[k] (T → k)}
    (injective : Function.Injective coord) :
    ∃ b : T → E, ∀ x : E, ∑ i, coord x i • b i = x := by
  classical
  obtain ⟨L,hL⟩ := coord.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr injective)
  refine ⟨fun i => L (Pi.single i 1),fun x => ?_⟩
  calc
    (∑ i, coord x i • L (Pi.single i 1)) = L (∑ i, Pi.single i (coord x i)) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← map_smul]
      congr 1
      funext j
      by_cases h : j = i
      · subst j; simp
      · simp [h]
    _ = L (coord x) := by rw [Finset.univ_sum_single]
    _ = x := LinearMap.congr_fun hL x

theorem linear_expression {T U : Type*} [Fintype T] {coord : E →ₗ[k] (T → k)}
    {c : A → I → k} {P : A → E}
    (injective : Function.Injective coord) (h : Expressed coord c P)
    (L : E →ₗ[k] F) (output : F →ₗ[k] (U → k)) :
    Expressed output c (fun a => L (P a)) := by
  intro j
  obtain ⟨b,hb⟩ := decode_coordinates injective
  obtain ⟨p,hp⟩ := Expression.sum Finset.univ
    (fun i a => coord (P a) i * output (L (b i)) j)
    (fun i _ => (h i).mul (Expression.const _))
  refine ⟨p,fun a => (hp a).trans ?_⟩
  dsimp only
  conv_rhs => rw [← hb (P a)]
  rw [map_sum, map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, map_smul]
  rfl

theorem bilinear_expression {T U V : Type*} [Fintype T] [Fintype U]
    {coordE : E →ₗ[k] (T → k)} {coordF : F →ₗ[k] (U → k)} {c : A → I → k}
    {P : A → E} {Q : A → F}
    (injE : Function.Injective coordE) (injF : Function.Injective coordF)
    (hP : Expressed coordE c P) (hQ : Expressed coordF c Q)
    (L : E →ₗ[k] F →ₗ[k] G) (output : G →ₗ[k] (V → k)) :
    Expressed output c (fun a => L (P a) (Q a)) := by
  intro z
  obtain ⟨b,hb⟩ := decode_coordinates injE
  obtain ⟨d,hd⟩ := decode_coordinates injF
  obtain ⟨p,hp⟩ := Expression.sum Finset.univ
    (fun i a => ∑ j, coordE (P a) i * (coordF (Q a) j * output (L (b i) (d j)) z))
    (fun i _ => Expression.sum Finset.univ _ (fun j _ =>
      (hP i).mul ((hQ j).mul (Expression.const _))))
  refine ⟨p,fun a => (hp a).trans ?_⟩
  dsimp only
  conv_rhs => rw [← hb (P a), ← hd (Q a)]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ac_rfl))

#print axioms linear_expression
#print axioms bilinear_expression

end HigherReconstruction.Moser.AffineZariski
