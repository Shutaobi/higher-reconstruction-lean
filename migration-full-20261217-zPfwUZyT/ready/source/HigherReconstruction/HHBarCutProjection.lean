import HigherReconstruction.HHBarCutCohomology

/-!
# §4: the comparison maps between good dg truncations

The direction uses bottom degrees c ≤ b: one discards more at b.
At the common endpoint the map is identity. All comparison maps
are genuine surjective k-algebra maps commuting with the differential.
-/

namespace HigherReconstruction.HHBarMap.DGSide
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u

variable {k A R Q S T X Y : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  {M : Model k A R} {P : DGSide M Q} {U : RightAct k R S}


variable {B : Type u} {E : Model k B R}

variable (P) (c : ℤ)


variable {c} {b a : ℤ}

theorem discard_mono (h : c ≤ b) : P.discard c ≤ P.discard b := by
  apply P.discard_le c
  · intro j hj y hy
    exact P.drop_low b hy (by omega)
  · intro x hx
    rcases lt_or_eq_of_le h with lt|rfl
    · exact P.drop_low b (P.dQ_grade hx) (by omega)
    · exact P.drop_edge c hx

noncomputable def cutLinear (h : c ≤ b) : P.Trunc c →ₗ[k] P.Trunc b :=
  P.descend c (P.projCut b).toLinearMap (fun x hx =>
    (P.projCut_zero b x).mpr (P.discard_mono h hx))

theorem cutLinear_mk (h : c ≤ b) (x : Q) :
    P.cutLinear h (P.projCut c x) = P.projCut b x := rfl

theorem cutLinear_mul (h : c ≤ b) (x y : P.Trunc c) :
    P.cutLinear h (x*y) = P.cutLinear h x * P.cutLinear h y := by
  obtain ⟨x,rfl⟩ := P.projCut_surj c x
  obtain ⟨y,rfl⟩ := P.projCut_surj c y
  rw [← map_mul,cutLinear_mk,cutLinear_mk,cutLinear_mk,map_mul]

theorem cutLinear_one (h : c ≤ b) : P.cutLinear h 1 = 1 := by
  rw [← map_one (P.projCut c),cutLinear_mk,map_one]

noncomputable def cutMap (h : c ≤ b) : P.Trunc c →ₐ[k] P.Trunc b :=
  AlgHom.ofLinearMap (P.cutLinear h) (P.cutLinear_one h) (P.cutLinear_mul h)

theorem cutMap_mk (h : c ≤ b) (x : Q) :
    P.cutMap h (P.projCut c x) = P.projCut b x := rfl

theorem cutMap_surj (h : c ≤ b) : Function.Surjective (P.cutMap h) := by
  intro y
  obtain ⟨x,rfl⟩ := P.projCut_surj b y
  exact ⟨P.projCut c x,P.cutMap_mk h x⟩

theorem cutMap_id (x : P.Trunc c) : P.cutMap (le_refl c) x = x := by
  obtain ⟨y,rfl⟩ := P.projCut_surj c x
  exact P.cutMap_mk (le_refl c) y

theorem cutMap_comp (h : c ≤ b) (e : b ≤ a) (x : P.Trunc c) :
    P.cutMap e (P.cutMap h x) = P.cutMap (h.trans e) x := by
  obtain ⟨y,rfl⟩ := P.projCut_surj c x
  rw [cutMap_mk,cutMap_mk,cutMap_mk]

theorem cutMap_d (h : c ≤ b) (x : P.Trunc c) :
    P.cutMap h (P.truncD c x) = P.truncD b (P.cutMap h x) := by
  obtain ⟨y,rfl⟩ := P.projCut_surj c x
  rw [truncD_mk,cutMap_mk,cutMap_mk,truncD_mk]

theorem cutMap_weight (h : c ≤ b) {i : ℤ} {x : P.Trunc c} (hx : x ∈ P.truncW c i) :
    P.cutMap h x ∈ P.truncW b i := by
  obtain ⟨y,hy,rfl⟩ := P.trunc_repr c hx
  rw [cutMap_mk]
  exact P.trunc_mem b hy

theorem cutMap_kernel (h : c ≤ b) (x : Q) :
    P.cutMap h (P.projCut c x) = 0 ↔ x ∈ P.discard b :=
  (congrArg (· = 0) (P.cutMap_mk h x)).to_iff.trans (P.projCut_zero b x)

#print axioms cutMap_surj
#print axioms cutMap_comp
#print axioms cutMap_d
end HigherReconstruction.HHBarMap.DGSide

