import HigherReconstruction.GJAlgebra
import HigherReconstruction.GJCoho
import HigherReconstruction.GJBound

/-!
# The actual cycle algebra and its boundary ideal in §7 coordinates
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.Moser
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree sumCuts_add sumCuts_mul_left sumCuts_mul_right)
open scoped TensorProduct Classical
universe u
variable {k J : Type u} [Field k]

open Ordinary Coh

variable [Fintype J] {W : Series k J} (G : Gamma (bouquet J) W)

set_option maxHeartbeats 800000

def raw : G.dg.T →ₗ[k] PathArray k J := (span G.gr).subtype

def into (i : ℤ) (x : PathArray k J) (hx : x ∈ G.gr.C i) : G.dg.T :=
  (⟨x,contains G.gr i hx⟩ : span G.gr)

theorem intograde (i : ℤ) (x : PathArray k J) (hx : x ∈ G.gr.C i) :
    into G i x hx ∈ G.dg.gr.C i := hx

theorem grade_raw {i : ℤ} {x : G.dg.T} (hx : x ∈ G.dg.gr.C i) : raw G x ∈ G.gr.C i := hx

theorem raw_d (x : G.dg.T) : raw G (G.dg.gr.d x) = G.gr.d (raw G x) := rfl

def decode : Z G.dg →ₗ[k] Formal k J :=
  (((series k J).comp (raw G)).comp (Z G.dg).subtype).codRestrict _ (fun _ => series_valid _)

theorem decode_at (x : Z G.dg) : (decode G x).val = series k J (raw G x.val) := rfl

def cycleFor (x : PathArray k J) (hx : x ∈ G.gr.C 0) : Z G.dg :=
  cycle G.dg _ (intograde G 0 x hx)

theorem decode_bijective : Function.Bijective (decode G) := by
  constructor
  · intro x y he
    have h : raw G x.val = raw G y.val := series_inj G (grade_raw G x.property.1)
      (grade_raw G y.property.1) (congrArg Subtype.val he)
    exact Subtype.ext (Subtype.ext h)
  · intro P
    exact ⟨cycleFor G _ (realize_mem G (readList k J P.val)),Subtype.ext (series_realize P.property)⟩

def coordinates : Z G.dg ≃ₗ[k] Formal k J :=
  LinearEquiv.ofBijective (decode G) (decode_bijective G)

theorem coordinates_mul (x y : Z G.dg) :
    coordinates G ((Coh.cycles G.dg).mul x y) =
      (formal k J).mul (coordinates G x) (coordinates G y) :=
  Subtype.ext (series_product G (raw G x.val) (raw G y.val))

theorem image : (B G.dg).map (coordinates G).toLinearMap = relations W := by
  apply Submodule.ext
  intro P
  change (∃ z ∈ B G.dg, coordinates G z = P) ↔ P.val ∈ jac (order J) W
  rw [←boundaries_eq G,mem_boundary]
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨u,hu,he⟩ := (bd_iff G.dg z).mp hz
    refine ⟨raw G u,grade_raw G hu,?_⟩
    change _ = series k J (raw G z.val)
    rw [he,raw_d]
  · rintro ⟨x,hx,he⟩
    let y := into G (-1) x hx
    have hy := intograde G (-1) x hx
    let z := cycle G.dg (G.dg.gr.d y) (G.dg.gr.shift hy)
    exact ⟨z,(bd_iff G.dg z).mpr ⟨y,hy,rfl⟩,Subtype.ext he⟩

#print axioms decode_bijective
#print axioms coordinates_mul
#print axioms image
end HigherReconstruction.PCDual.GZ.Jacobi
