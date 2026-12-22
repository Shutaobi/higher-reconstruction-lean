import HigherReconstruction.DiagonalWalkCentral
import HigherReconstruction.DiagonalWalkClosed
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
namespace Table
universe a b c
variable {T : Type a} {J : Type b} {K : Type c}
    {L : Table.{u,v,w} k S} {M : Table.{u,v,a} k T}
    {U V W Z : S} {q t l : ℤ}


namespace Walk
variable {p q r s n : ℤ} {x y z d u₀ v₀ : S} {A : L.Embedding M}
set_option maxHeartbeats 1100000


structure Cycle (L : Table.{u,v,w} k S) (r : ℤ) where
  terms : TermsAt L r
  linear : Multilinear terms
  cycle : Closed terms

namespace Cycle
variable (c : Walk.Cycle L 0)

def fromCenter (z₀ : L.Strict) : Walk.Cycle L 0 :=
  ⟨constant z₀,constant_linear _,constant_closed _⟩

def restrict (q : Total A) (t : Walk.Cycle M r) : Walk.Cycle L r :=
  ⟨pull q t.terms,Fits.linear (pull_fits q t.terms) q t.linear,pull_closed _ _ t.cycle⟩

theorem restrict_eq (q : Total A) (t : Walk.Cycle M r) :
    Fits A (restrict q t).terms t.terms := pull_fits q _

def unary (x y : S) : (L.hom x y).X 0 →ₗ[k] (L.hom x y).X (-1) :=
  Classical.choose (c.linear (p:=0) (n:=-1) (.nil y) (.nil x) rfl)

theorem unary_eq (a : (L.hom x y).X 0) : c.unary x y a = c.terms (cons a (.nil x)) (n:=-1) rfl :=
  (Classical.choose_spec (c.linear (p:=0) (n:=-1) (.nil y) (.nil x) rfl) a).symm

theorem unary_zero :
    c.terms (cons (0 : (L.hom x y).X 1) (.nil x)) (n:=0) rfl = 0 := by
  obtain ⟨t,h⟩ := c.linear (p:=1) (n:=0) (.nil y) (.nil x) rfl
  exact (h _).trans (map_zero _)

theorem homotopy (a : L.ZMap x y 0) :
    (L.hom x y).d (-1) (-c.unary x y a.val) =
      L.m (zero_add 0) (head c.terms y) a.val - L.m (zero_add 0) a.val (head c.terms x) := by
  have e := c.cycle (n:=-1) (cons a.val (.nil x)) rfl
  have b := rhs_one c.terms a.val rfl
  have d : c.terms (cons ((L.hom x y).d 0 a.val) (.nil x)) (n:=0) rfl = 0 :=
    (term_congr c.terms (congrArg (fun b : (L.hom x y).X 1 => cons b (.nil x)) a.property)).trans
      c.unary_zero
  rw [d,sub_zero] at b
  rw [map_neg,c.unary_eq]
  exact (congrArg Neg.neg (e.trans b)).trans (neg_sub _ _)

def jet : L.Jet where
  z x := ⟨head c.terms x,empty_closed c.cycle x⟩
  h x y := -c.unary x y
  dh := c.homotopy

theorem central_head (z₀ : L.Strict) : (fromCenter z₀).jet.z = z₀.z := by
  funext x
  exact Subtype.ext (constant_head z₀ _)

#print axioms restrict_eq
#print axioms jet
#print axioms central_head
#check Walk.Cycle
end Cycle
end Walk
end Table
end HigherReconstruction.PointRecovery.Morita
end
