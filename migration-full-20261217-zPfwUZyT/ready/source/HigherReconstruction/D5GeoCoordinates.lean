import HigherReconstruction.D5GeoSqrt

/-!
# Formal coordinates on a three-dimensional disk

The change of variables is a power-series substitution, not
merely a claim about its linear term. Coefficients are allowed to
be arbitrary series in the translation coordinate u alone.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

open GenericDoubleRoot
variable {K : Type*} [Field K] [CharZero K] {L : Type*} [Field L]

namespace Chart
open MvPowerSeries

inductive Axis where
  | x | u | z
  deriving DecidableEq

instance : Finite Axis := by
  apply Finite.of_surjective (fun i : Fin 3 => if i = 0 then Axis.x else
    if i = 1 then Axis.u else Axis.z)
  rintro (_|_|_)
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

abbrev Ring3 (L : Type*) := MvPowerSeries Axis L
abbrev Disk (L : Type*) := PowerSeries L

theorem embedSubst : HasSubst (fun _ : Unit => (X Axis.u : Ring3 L)) :=
  hasSubst_of_constantCoeff_zero (fun _ => constantCoeff_X _)

def embed : Disk L →ₐ[L] Ring3 L := substAlgHom embedSubst

@[simp] theorem embed_X : embed (PowerSeries.X : Disk L) = X Axis.u :=
  substAlgHom_X embedSubst ()

@[simp] theorem embed_C (a : L) : embed (PowerSeries.C a) = C a :=
  AlgHom.commutes embed a

theorem composed {ι κ τ : Type*} {a : ι → MvPowerSeries κ L}
    {b : κ → MvPowerSeries τ L} {d : ι → MvPowerSeries τ L}
    (ha : HasSubst a) (hb : HasSubst b) (hd : HasSubst d)
    (h : ∀ i, substAlgHom (R:=L) hb (a i) = d i) (w : MvPowerSeries ι L) :
    substAlgHom (R:=L) hb (substAlgHom (R:=L) ha w) = substAlgHom (R:=L) hd w := by
  rw [substAlgHom_comp_substAlgHom_apply,coe_substAlgHom (ha.comp hb),coe_substAlgHom hd,funext h]

theorem composed_id {ι κ : Type*} {a : ι → MvPowerSeries κ L}
    {b : κ → MvPowerSeries ι L} (ha : HasSubst a) (hb : HasSubst b)
    (h : ∀ i, substAlgHom (R:=L) hb (a i) = X i) (w : MvPowerSeries ι L) :
    substAlgHom (R:=L) hb (substAlgHom (R:=L) ha w) = w := by
  rw [composed ha hb HasSubst.X h,coe_substAlgHom,subst_self]
  rfl

variable (a b c : Disk L)

def triple : Axis → Ring3 L
 | .x => embed a * X Axis.x
 | .u => X Axis.u
 | .z => embed b * X Axis.z + embed c * X Axis.u

theorem tripleSubst : HasSubst (triple a b c) := by
  apply hasSubst_of_constantCoeff_zero
  rintro (_|_|_) <;> simp [triple]

def change : Ring3 L →ₐ[L] Ring3 L := substAlgHom (tripleSubst a b c)

theorem change_X (i : Axis) : change a b c (X i) = triple a b c i :=
  substAlgHom_X (tripleSubst a b c) i

@[simp] theorem change_embed (w : Disk L) : change a b c (embed w) = embed w :=
  composed embedSubst (tripleSubst a b c) embedSubst
    (fun _ => change_X a b c Axis.u) w

theorem revert_triple (a' b' c' : Disk L)
    (ha : a*a' = 1) (hb : b*b' = 1) (hc : b*c' + c = 0) (i : Axis) :
    change a' b' c' (triple a b c i) = X i := by
  cases i
  · simp only [triple,map_mul,change_X,change_embed]
    rw [← mul_assoc,← map_mul,ha,map_one,one_mul]
  · exact change_X _ _ _ _
  · simp only [triple,map_mul,map_add,change_X,change_embed]
    rw [mul_add,← mul_assoc,← map_mul,hb,map_one,one_mul,add_assoc,← mul_assoc,
      ← add_mul,← map_mul,← map_add,hc,map_zero,zero_mul,add_zero]

theorem revert_change (a' b' c' : Disk L)
    (ha : a*a' = 1) (hb : b*b' = 1) (hc : b*c' + c = 0) :
    (change a' b' c').comp (change a b c) = AlgHom.id L (Ring3 L) := by
  apply AlgHom.ext
  exact composed_id (tripleSubst a b c) (tripleSubst a' b' c')
    (revert_triple a b c a' b' c' ha hb hc)

def triangular (s r : (Disk L)ˣ) (w : Disk L) : Ring3 L ≃ₐ[L] Ring3 L :=
  AlgEquiv.ofAlgHom (change s r w) (change ↑s⁻¹ ↑r⁻¹ (-(↑r⁻¹ * w)))
    (revert_change _ _ _ _ _ _ s.inv_val r.inv_val (add_neg_cancel _))
    (revert_change _ _ _ _ _ _ s.val_inv r.val_inv
      (by rw [mul_neg,← mul_assoc,show (r : Disk L) * ↑r⁻¹ = 1 from r.val_inv,one_mul,neg_add_cancel]))

theorem triangular_apply (s r : (Disk L)ˣ) (w : Disk L) (v : Ring3 L) :
    triangular s r w v = change s r w v := rfl

end Chart

end HigherReconstruction.D5Contact.Formal.Geometry
