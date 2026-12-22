import HigherReconstruction.OddRoofBasis

/-! Suspended associative operations on actual monomial bases. The
chain maps below are equalities of all Taylor coefficients; no dimension
comparison is used. On arbitrary cochains the same projection on outputs
is not asserted to preserve brackets. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 600000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
variable {T : Type*} {p q : ℤ}
variable [CharZero k]
variable (P : Palette k I)

def mu₀ : Co k (P.S × ℤ)
  | [a,b] => koszulSign k (wt false P.g a) • P.basic.repr (P.basic a * P.basic b)
  | _ => 0

def mu₁ : Co k (P.S × ℤ)
  | [a,b] => koszulSign k (wt true P.g a) • P.odd.repr (P.odd a * P.odd b)
  | _ => 0

theorem mu_base : rel twice zeroQ 0 (mu₀ P) (mu₁ P) := by
  intro w
  rw [deg_zero,zero_add,sign_zero,one_smul]
  match w with
  | [] | [_] | _::_::_::_ => exact map_zero _
  | [a,b] =>
    apply P.odd.repr.symm.injective
    rw [decode_base,List.map_cons,List.map_cons,List.map_nil,mu₀,mu₁,
      map_smul P.basic.repr.symm,map_smul P.odd.repr.symm,
      LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,doubled_degree,
      u_basis,u_basis,← map_mul base]
    exact map_smul liftL _ _

theorem mu_fixed : Fixed (mu₁ P) := by
  rw [fixed_iff]
  intro w
  match w with
  | [] | [_] | _::_::_::_ => simp [mu₁]
  | [a,b] =>
    apply P.odd.repr.symm.injective
    rw [decode_sigma,mu₁,map_smul,map_smul,LinearEquiv.symm_apply_apply,map_smul,
      sigma_mul,q_basis,q_basis,smul_mul_assoc,mul_smul_comm]
    have e : degree chargeQ [a,b] = chargeQ a + chargeQ b := by simp [degree]
    rw [e,koszulSign_add,mul_smul,smul_comm (koszulSign k (wt true P.g a)) (koszulSign k (chargeQ a)),
      smul_comm (koszulSign k (wt true P.g a)) (koszulSign k (chargeQ b)),
      map_smul P.odd.repr.symm,LinearEquiv.symm_apply_apply]

omit [CharZero k] in
theorem Fixed.opList (hs : List (Op k (T × ℤ))) (h : ∀ z ∈ hs, Fixed z.2) :
    List.Forall₂ (opRel id chargeQ) hs hs := by
  induction hs with
  | nil => exact .nil
  | cons a as ih =>
    exact .cons ⟨rfl,h a List.mem_cons_self⟩ (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

omit [CharZero k] in
theorem Fixed.braces {g : T × ℤ → ℤ} {f : Co k (T × ℤ)} (hf : Fixed f)
    {hs : List (Op k (T × ℤ))} (h : ∀ z ∈ hs, Fixed z.2) :
    Fixed (brace g f hs) := rel.braces hf (fun _ => rfl) (Fixed.opList _ h)

def opRestrict (z : Op k (P.S × ℤ)) : Op k (P.S × ℤ) := (z.1,restrict P z.2)

theorem restrict_braces {f : Co k (P.S × ℤ)} (hf : Fixed f) (hs : List (Op k (P.S × ℤ)))
    (h : ∀ z ∈ hs, Fixed z.2) :
    restrict P (brace (wt true P.g) f hs) =
      brace (wt false P.g) (restrict P f) (hs.map (opRestrict P)) := by
  apply determined
  refine (strict P hf).braces (doubled_degree P.g) ?_
  induction hs with
  | nil => exact .nil
  | cons a as ih =>
    exact .cons ⟨rfl,strict P (h _ List.mem_cons_self)⟩
      (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

theorem restrict_bracket {f h : Co k (P.S × ℤ)} (hf : Fixed f) (hh : Fixed h) (p q : ℤ) :
    restrict P (bracket (wt true P.g) p q f h) =
      bracket (wt false P.g) p q (restrict P f) (restrict P h) :=
  determined P ((strict P hf).brackets (strict P hh) (doubled_degree P.g) p q)

theorem restrict_cup {f h : Co k (P.S × ℤ)} (hf : Fixed f) (hh : Fixed h) (p q : ℤ) :
    restrict P (cup (wt true P.g) (mu₁ P) p q f h) =
      cup (wt false P.g) (mu₀ P) p q (restrict P f) (restrict P h) :=
  determined P ((strict P hf).cups (strict P hh) (mu_base P) (doubled_degree P.g) p q)

theorem restrict_differential {f : Co k (P.S × ℤ)} (hf : Fixed f) (p : ℤ) :
    restrict P (differential (wt true P.g) (mu₁ P) p f) =
      differential (wt false P.g) (mu₀ P) p (restrict P f) :=
  determined P ((strict P hf).differentials (mu_base P) (doubled_degree P.g) p)

omit [CharZero k] in
theorem fixed_bracket {f h : Co k (P.S × ℤ)} (hf : Fixed f) (hh : Fixed h) (p q : ℤ) :
    Fixed (bracket (wt true P.g) p q f h) :=
  rel.brackets hf hh (fun _ => rfl) p q

theorem fixed_cup {f h : Co k (P.S × ℤ)} (hf : Fixed f) (hh : Fixed h) (p q : ℤ) :
    Fixed (cup (wt true P.g) (mu₁ P) p q f h) :=
  rel.cups hf hh (mu_fixed P) (fun _ => rfl) p q

theorem fixed_differential {f : Co k (P.S × ℤ)} (hf : Fixed f) (p : ℤ) :
    Fixed (differential (wt true P.g) (mu₁ P) p f) :=
  rel.differentials hf (mu_fixed P) (fun _ => rfl) p

#print axioms mu_base
#print axioms mu_fixed
#print axioms Fixed.braces
#print axioms restrict_braces
#print axioms restrict_bracket
#print axioms restrict_cup
#print axioms restrict_differential
#print axioms fixed_differential
end Taylor
end HigherReconstruction.OddRoof
