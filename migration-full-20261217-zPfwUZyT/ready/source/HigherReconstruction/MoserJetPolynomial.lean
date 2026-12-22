import HigherReconstruction.MoserPolynomialCoordinates
import HigherReconstruction.MoserPencilChartActual

/-! Polynomial evaluation of the actual word substitution and actual
jet multiplication. The generator coordinate map is the one used for
Zariski topology. -/

noncomputable section
namespace HigherReconstruction.Moser.InverseLimit

open HigherReconstruction.Moser.AffineZariski
open MvPolynomial

variable {k X I A : Type*} [Field k] {n : ℕ}

def bilinearJet : JetVec k X n →ₗ[k] JetVec k X n →ₗ[k] JetVec k X n where
  toFun := leftJet
  map_add' a b := by
    apply LinearMap.ext
    intro c
    exact (rightJet c).map_add a b
  map_smul' r a := by
    apply LinearMap.ext
    intro c
    exact (rightJet c).map_smul r a

theorem expressed_jet_add {c : A → I → k} {P Q : A → JetVec k X n}
    (hP : Expressed (coefficientMap n) c P) (hQ : Expressed (coefficientMap n) c Q) :
    Expressed (coefficientMap n) c (fun a => jAdd (P a) (Q a)) := by
  intro i
  obtain ⟨p,hp⟩ := (hP i).add (hQ i)
  exact ⟨p, fun a => (hp a).trans (congrFun ((coefficientMap n).map_add (P a) (Q a)) i).symm⟩

theorem expressed_jet_scale {c : A → I → k} {P : A → JetVec k X n}
    (hP : Expressed (coefficientMap n) c P) (r : k) :
    Expressed (coefficientMap n) c (fun a => jScale r (P a)) := by
  intro i
  obtain ⟨p,hp⟩ := (Expression.const r).mul (hP i)
  exact ⟨p, fun a => (hp a).trans (congrFun ((coefficientMap n).map_smul r (P a)) i).symm⟩

theorem expressed_jet_const {c : A → I → k} (p : JetVec k X n) :
    Expressed (coefficientMap n) c (fun _ => p) := fun i => Expression.const (coefficientMap n p i)

def endoLinear (F : JetEndo k X n) : JetVec k X n →ₗ[k] JetVec k X n where
  toFun := F.run
  map_add' := F.add
  map_smul' := F.smul

theorem jetWord_polynomial [Fintype X] {c : A → I → k} (F : A → JetEndo k X n)
    (hF : ∀ x, Expressed (coefficientMap n) c (fun a => (F a).assign x))
    (p : JetVec k X n) :
    Expressed (coefficientMap n) c (fun a => (F a).run p) := by
  obtain ⟨q,rfl⟩ := polyJet_surj n p
  induction q using word_ind with
  | one w =>
    induction w with
    | nil =>
      simpa only [polyJet_one, JetEndo.one] using expressed_jet_const (c:=c) (trunc n fUnit)
    | cons x w iw =>
      have hh := bilinear_expression (coefficient_injective n) (coefficient_injective n) (hF x) iw
        bilinearJet (coefficientMap n)
      have z : word k (x::w) = cat k X (word k [x]) (word k w) := (cat_word [x] w).symm
      simpa only [z, polyJet_cat, JetEndo.mul, polyJet_letter, JetEndo.assign] using hh
  | zero =>
    have z : polyJet (k := k) (X := X) n 0 = jScale 0 (trunc n fUnit) := by
      rw [← polyJet_one, ← polyJet_smul, zero_smul]
    simpa only [z, JetEndo.smul, JetEndo.one] using
      expressed_jet_const (c:=c) (jScale 0 (trunc n fUnit))
  | add p q hp hq =>
    simpa only [polyJet_add, JetEndo.add] using expressed_jet_add hp hq
  | smul r p hp =>
    simpa only [polyJet_smul, JetEndo.smul] using expressed_jet_scale hp r

theorem leftCoordinates [Fintype X] (f : JetAut k X n) (i : AutIndex X n) :
    Expression (autCoordinates n) (fun g => autCoordinates n (f*g) i) :=
  linear_expression (coefficient_injective n)
    (fun j => Expression.coord (i.1,j)) (endoLinear f.val) (coefficientMap n) i.2

theorem rightCoordinates [Fintype X] (f : JetAut k X n) (i : AutIndex X n) :
    Expression (autCoordinates n) (fun g => autCoordinates n (g*f) i) :=
  jetWord_polynomial (c:=autCoordinates n) (fun g : JetAut k X n => g.val)
    (fun x j => Expression.coord (x,j)) (f.val.assign i.1) i.2

theorem dropCoordinates [Fintype X] {m : ℕ} (h : n ≤ m) (i : AutIndex X n) :
    Expression (autCoordinates (k:=k) (X:=X) m) (fun g => autCoordinates n (JetAut.drop h g) i) := by
  have p := linear_expression (E:=JetVec k X m) (F:=JetVec k X n) (P := fun (g : JetAut k X m) => (g.val.assign i.1 : JetVec k X m)) (coefficient_injective (k:=k) (X:=X) m)
    (fun j => Expression.coord (c := autCoordinates (k:=k) m) (i.1,j))
    (restLinear h) (coefficientMap n) i.2
  obtain ⟨q,hq⟩ := p
  refine ⟨q, fun g => (hq g).trans ?_⟩
  change coefficientMap n (rest h (g.run (trunc m (letter k i.1)))) i.2 =
    coefficientMap n ((JetAut.drop h g).run (trunc n (letter k i.1))) i.2
  rw [← JetAut.drop_run h, rest_trunc]

#print axioms jetWord_polynomial
#print axioms leftCoordinates
#print axioms rightCoordinates
#print axioms dropCoordinates

end HigherReconstruction.Moser.InverseLimit
