import HigherReconstruction.D5GeoOrderedIso
import HigherReconstruction.D5GeoOrderedPick

/-! # Evaluating all scalar series in the central time parameter -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

namespace Disk
open GenericDoubleRoot Singular
variable {K : Type*} [Field K]

namespace Ordered

abbrev Z (b : Weyl.Vec (Base K)) := ↥(Subalgebra.center (Base K) (Space b))
abbrev base (b : Weyl.Vec (Base K)) := algebraMap (Base K) (Z b)
def coeffsK (b : Weyl.Vec (Base K)) : K →+* Z b := (base b).comp PowerSeries.C

namespace Change
variable (C : Change K) (b : Weyl.Vec (Base K)) (hc : C.Central b)

theorem evaluate_surj : Function.Surjective (C.evaluate b hc) := by
  intro y
  obtain ⟨p,rfl⟩ := surj (ideal K) b y
  obtain ⟨q,rfl⟩ := C.surjective p
  exact ⟨q,rfl⟩

def substRaw : Base K →+* Space b :=
  (C.evaluate b hc).comp (algebraMap (Base K) (P K))

theorem central_series (r : Base K) :
    C.substRaw b hc r ∈ Subalgebra.center (Base K) (Space b) := by
  apply Subalgebra.mem_center_iff.mpr
  intro y
  obtain ⟨p,rfl⟩ := C.evaluate_surj b hc y
  change C.evaluate b hc p * C.evaluate b hc (algebraMap _ _ r) =
    C.evaluate b hc (algebraMap _ _ r) * C.evaluate b hc p
  rw [← (C.evaluate b hc).map_mul,← (C.evaluate b hc).map_mul,Algebra.commutes]

def substitute : Base K →+* Z b where
  toFun r := ⟨C.substRaw b hc r,C.central_series b hc r⟩
  map_one' := Subtype.ext ((C.substRaw b hc).map_one)
  map_zero' := Subtype.ext ((C.substRaw b hc).map_zero)
  map_mul' p q := Subtype.ext ((C.substRaw b hc).map_mul p q)
  map_add' p q := Subtype.ext ((C.substRaw b hc).map_add p q)

theorem substitute_apply (r : Base K) :
    (C.substitute b hc r : Space b) = C.evaluate b hc (algebraMap (Base K) (P K) r) := rfl

theorem substitute_time :
    (C.substitute b hc t : Space b) = toA b C.T := by
  rw [substitute_apply,eval_apply,← C.action_time]
  rfl

theorem substitute_fixed :
    (C.substitute b hc).comp PowerSeries.C = coeffsK b := by
  apply RingHom.ext
  intro k
  apply Subtype.ext
  change (C.substitute b hc (PowerSeries.C k) : Space b) =
    algebraMap (Base K) (Space b) (PowerSeries.C k)
  rw [substitute_apply,eval_apply,← mul_one (algebraMap _ (P K) _),
    ← Algebra.smul_def,action_smul,action_one,map_smul,map_one,Algebra.smul_def,mul_one]

theorem eval_vertex (i : V) : C.evaluate b hc (e i) = vertex b i := by
  rw [eval_apply,action_vertex]; rfl

theorem eval_diag (a : Weyl.Vec (Base K)) :
    C.evaluate b hc (diag (Weyl.momentE a)) =
      (stdD b).Evalue (C.substitute b hc ∘ a) := by
  rw [Diagram.Evalue,← Weyl.map_moment]
  simp only [diag,Diagram.diagZ,Function.comp_apply,substitute_apply,Algebra.smul_def,
    (C.evaluate b hc).map_add,(C.evaluate b hc).map_mul,C.eval_vertex]
  rfl

theorem eval_arrow (j : Edge) : C.evaluate b hc (arrow j) = toA b (C.U j) := by
  rw [eval_apply,action_arrow]

theorem eval_moment : C.evaluate b hc μ = moment (fun j => toA b (C.U j)) := by
  simp only [μ,term,(C.evaluate b hc).map_add,(C.evaluate b hc).map_sub,
    (C.evaluate b hc).map_mul,eval_arrow,moment,oriented,bracket]

end Change

end Ordered

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
