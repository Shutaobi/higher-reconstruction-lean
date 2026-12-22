import HigherReconstruction.OddRoofGlue
import HigherReconstruction.OddRoofSparse

/-! A chain homotopy inverse for literal restriction on the normalized
fixed complex. This is a constructive cochain computation. Neither finite
dimensionality of HH nor a comparison with the small resolution is assumed.
The inverse is linear, not asserted to preserve braces. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
set_option maxHeartbeats 1300000
set_option maxRecDepth 3000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
variable (P : Palette k I)

omit [CharZero k] in
theorem avg_mem {p : ℤ} {f : Arrays P} (hf : f ∈ oddC P p) : avg f ∈ plusC P p :=
  (reynolds P p ⟨f,hf⟩).property

theorem odd_stable {p : ℤ} {f : Arrays P} (hf : f ∈ oddC P p) :
    δ (d P) p f ∈ oddC P (p+1) := (odd_unit P).stable hf

theorem plus_stable {p : ℤ} {f : Arrays P} (hf : f ∈ plusC P p) :
    δ (d P) p f ∈ plusC P (p+1) := (plusD P p ⟨f,hf⟩).property

theorem rest_mem {p : ℤ} {f : Arrays P} (hf : f ∈ oddC P p) :
    restrict P f ∈ evenC P p := (projection P p ⟨f,hf⟩).property

def back (p : ℤ) : Module.End k (Arrays P) := avg.comp ((glue P p).comp (sparse P))

theorem back_eval (p : ℤ) (f : Arrays P) : back P p f = avg (glue P p (sparse P f)) := rfl

theorem back_mem {p : ℤ} {f : Arrays P} (hf : f ∈ evenC P p) : back P p f ∈ plusC P p :=
  by rw [back_eval]; exact avg_mem P (glue_mem P (sparse_mem P hf).1)

theorem back_section {p : ℤ} {f : Arrays P} (hf : f ∈ evenC P p) :
    restrict P (back P p f) = f := by
  rw [back_eval,restrict_avg,glue_restrict P (sparse_mem P hf),sparse_section]

theorem back_chain {p : ℤ} {f : Arrays P} (hf : f ∈ evenC P p) :
    δ (d P) p (back P p f) = back P (p+1) (δ (dg₀ P) p f) := by
  have hs := sparse_mem P hf
  have hd := sparse_mem P ((even_unit P).stable hf)
  have e : restrict P (δ (d P) p (sparse P f)) = restrict P (sparse P (δ (dg₀ P) p f)) := by
    rw [d,restrict_δ,sparse_section,sparse_section]
  rw [back_eval,back_eval,d,← avg_δ,glue_chain P hs.1,glue_congr P (plus_stable P hs) hd e]

def fixedH (p : ℤ) : Module.End k (Arrays P) := avg.comp (hom P p)

theorem fixedH_eval (p : ℤ) (f : Arrays P) : fixedH P p f = avg (hom P p f) := rfl

theorem fixedH_mem {p : ℤ} {f : Arrays P} (hf : f ∈ plusC P p) :
    fixedH P p f ∈ plusC P (p-1) := avg_mem P (hom_mem P hf.1)

theorem back_restrict {p : ℤ} {f : Arrays P} (hf : f ∈ plusC P p) :
    back P p (restrict P f) = avg (glue P p f) := by
  rw [back_eval,glue_congr P (sparse_mem P (rest_mem P hf.1)) hf (sparse_section P _)]

theorem literal_homotopy {p : ℤ} {f : Arrays P} (hf : f ∈ plusC P p) :
    δ (d P) (p-1) (fixedH P p f) + fixedH P (p+1) (δ (d P) p f) =
      f - back P p (restrict P f) := by
  rw [back_restrict P hf,glue_eval,map_sub,map_add,avg_of_fixed (mem_fixed.mp hf.2),
    fixedH_eval,fixedH_eval,d,← avg_δ]
  abel

/-- On the unrestricted normalized odd complex compose the two homotopies. -/
def totalH (p : ℤ) : Module.End k (Arrays P) := K P + (fixedH P p).comp avg

theorem totalH_eval (p : ℤ) (f : Arrays P) : totalH P p f = K P f + fixedH P p (avg f) := rfl

theorem totalH_mem {p : ℤ} {f : Arrays P} (hf : f ∈ oddC P p) :
    totalH P p f ∈ oddC P (p-1) :=
  (oddC P (p-1)).add_mem (K_mem P hf) (fixedH_mem P (avg_mem P hf)).1

theorem total_homotopy {p : ℤ} {f : Arrays P} (hf : f ∈ oddC P p) :
    δ (d P) (p-1) (totalH P p f) + totalH P (p+1) (δ (d P) p f) =
      f - back P p (restrict P f) := by
  rw [totalH_eval,totalH_eval,map_add,add_add_add_comm,d,K_equation P hf,avg_δ,
    literal_homotopy P (avg_mem P hf),restrict_avg]
  abel

def inverse (p : ℤ) : evenC P p →ₗ[k] plusC P p := (back P p).restrict (fun _ => back_mem P)

theorem inverse_chain (p : ℤ) :
    (plusD P p).comp (inverse P p) = (inverse P (p+1)).comp (evenD P p) := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  exact back_chain P f.property

theorem inverse_section (p : ℤ) :
    (literal P p).comp (inverse P p) = LinearMap.id := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  exact back_section P f.property

theorem lift_cycle {p : ℤ} {f : Arrays P} (hf : f ∈ evenC P p) (hz : δ (dg₀ P) p f = 0) :
    back P p f ∈ plusC P p ∧ δ (d P) p (back P p f) = 0 ∧ restrict P (back P p f) = f :=
  ⟨back_mem P hf,by rw [back_chain P hf,hz,map_zero],back_section P hf⟩

theorem lift_primitive {p : ℤ} {f t : Arrays P} (hf : f ∈ plusC P p) (hz : δ (d P) p f = 0)
    (ht : t ∈ evenC P (p-1)) (he : δ (dg₀ P) (p-1) t = restrict P f) :
    fixedH P p f + back P (p-1) t ∈ plusC P (p-1) ∧
    δ (d P) (p-1) (fixedH P p f + back P (p-1) t) = f := by
  refine ⟨(plusC P _).add_mem (fixedH_mem P hf) (back_mem P ht),?_⟩
  have h := literal_homotopy P hf
  rw [hz,map_zero,add_zero] at h
  rw [map_add,h,back_chain P ht,sub_add_cancel,he,sub_add_cancel]

#print axioms back_section
#print axioms back_chain
#print axioms literal_homotopy
#print axioms total_homotopy
#print axioms inverse_chain
#print axioms inverse_section
#print axioms lift_cycle
#print axioms lift_primitive
end Prism
end Taylor
end HigherReconstruction.OddRoof
