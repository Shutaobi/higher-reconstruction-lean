import HigherReconstruction.HHBarCharBiGradedLengthProjections

/-! Compatible linear maps on the actual exhaustive length filtration
assemble to a linear map on the original bar degree. The choice of a
bound is immaterial by compatibility. No finite-arity restriction on
the resulting cochain, and no assumption of a global primitive. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap

variable {k A : Type*} [Field k] {g : A → ℤ} (D : RawDG k g)

theorem algebraicBarLength_le (q : ℤ) {n m : ℕ} (h : n≤m) :
    algebraicBarLength D n q ≤ algebraicBarLength D m q := by
  intro x hx
  have hn : x.val ∈ upperWords k A (n+2) := hx
  have hm : x.val ∈ upperWords k A (m+2) := by
    refine (Finsupp.mem_supported k x.val).mpr (fun w hw => ?_)
    have hlen : (FreeMonoid.toList w).length ≤ n+2 := (Finsupp.mem_supported k x.val).mp hn hw
    exact hlen.trans (Nat.add_le_add_right h 2)
  exact hm

variable {T : Type*} [AddCommGroup T] [Module k T]

def ActualLengthMapCompatible (q : ℤ) (F : ∀ n : ℕ, ↥(algebraicBarLength D n q) →ₗ[k] T) : Prop :=
  ∀ {n m : ℕ} (h : n≤m) (x : algebraicBarLength D n q),
    F m (Submodule.inclusion (algebraicBarLength_le D q h) x) = F n x

private def assembleActualLengthValue (q : ℤ)
    (F : ∀ n : ℕ, ↥(algebraicBarLength D n q) →ₗ[k] T) (x : (bar D).X q) : T :=
  F (algebraicBarLength_exhaustive_native D x).choose
    ⟨x,(algebraicBarLength_exhaustive_native D x).choose_spec⟩

private theorem assembleActualLengthValue_at (q : ℤ)
    (F : ∀ n : ℕ, ↥(algebraicBarLength D n q) →ₗ[k] T) (H : ActualLengthMapCompatible D q F)
    {n : ℕ} {x : (bar D).X q} (hx : x ∈ algebraicBarLength D n q) :
    assembleActualLengthValue D q F x = F n ⟨x,hx⟩ := by
  let a := (algebraicBarLength_exhaustive_native D x).choose
  let z : algebraicBarLength D a q := ⟨x,(algebraicBarLength_exhaustive_native D x).choose_spec⟩
  let m := max a n
  let za := Submodule.inclusion (algebraicBarLength_le D q (le_max_left a n)) z
  let zn := Submodule.inclusion (algebraicBarLength_le D q (le_max_right a n))
    (⟨x,hx⟩ : algebraicBarLength D n q)
  calc
    _ = F m za := (H (le_max_left a n) z).symm
    _ = F m zn := congrArg (F m) (Subtype.ext rfl)
    _ = _ := H (le_max_right a n) ⟨x,hx⟩

def assembleActualLengthMap (q : ℤ)
    (F : ∀ n : ℕ, ↥(algebraicBarLength D n q) →ₗ[k] T) (H : ActualLengthMapCompatible D q F) :
    (bar D).X q →ₗ[k] T where
  toFun := assembleActualLengthValue D q F
  map_add' x y := by
    let a := (algebraicBarLength_exhaustive_native D x).choose
    let b := (algebraicBarLength_exhaustive_native D y).choose
    let m := max a b
    have hx : x ∈ algebraicBarLength D m q :=
      algebraicBarLength_le D q (le_max_left a b) (algebraicBarLength_exhaustive_native D x).choose_spec
    have hy : y ∈ algebraicBarLength D m q :=
      algebraicBarLength_le D q (le_max_right a b) (algebraicBarLength_exhaustive_native D y).choose_spec
    calc
      _ = F m ((⟨x,hx⟩ : algebraicBarLength D m q) + ⟨y,hy⟩) :=
        assembleActualLengthValue_at D q F H ((algebraicBarLength D m q).add_mem hx hy)
      _ = F m ⟨x,hx⟩ + F m ⟨y,hy⟩ := map_add (F m) _ _
      _ = _ := congrArg₂ (·+·) (assembleActualLengthValue_at D q F H hx).symm
        (assembleActualLengthValue_at D q F H hy).symm
  map_smul' c x := by
    let a := (algebraicBarLength_exhaustive_native D x).choose
    have hx : x ∈ algebraicBarLength D a q := (algebraicBarLength_exhaustive_native D x).choose_spec
    calc
      _ = F a (c • (⟨x,hx⟩ : algebraicBarLength D a q)) :=
        assembleActualLengthValue_at D q F H ((algebraicBarLength D a q).smul_mem c hx)
      _ = c • F a ⟨x,hx⟩ := map_smul (F a) _ _
      _ = _ := congrArg (fun z : T => c • z) (assembleActualLengthValue_at D q F H hx).symm

theorem assembleActualLengthMap_onStage (q : ℤ)
    (F : ∀ n : ℕ, ↥(algebraicBarLength D n q) →ₗ[k] T) (H : ActualLengthMapCompatible D q F)
    {n : ℕ} (x : algebraicBarLength D n q) :
    assembleActualLengthMap D q F H x.val = F n x :=
  assembleActualLengthValue_at D q F H x.property

#print axioms assembleActualLengthMap
#print axioms assembleActualLengthMap_onStage
end HigherReconstruction.Characteristic.DiagonalBar
