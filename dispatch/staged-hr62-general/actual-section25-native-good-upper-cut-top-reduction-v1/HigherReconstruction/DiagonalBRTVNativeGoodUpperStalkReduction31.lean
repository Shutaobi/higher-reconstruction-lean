import HigherReconstruction.DiagonalBRTVStalkFreeBoundResolution31

/-! The good upper cutoff of the existing native bounded coherent
cochain. It is full below the cut, the actual kernel at the cut, and
zero above it. The inclusion is the original subtype map in every
degree and the lower endpoint is inherited. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory DiagonalTower
universe u v
variable {R : Type u} [CommRing R]

def nativeGoodUpperSubmodule31 (D : Cochain.{u,v} R) (a i : ℤ) :
    Submodule R (D.X i) :=
  if i < a then ⊤ else if i = a then LinearMap.ker (D.d i) else ⊥

theorem nativeGoodUpperSubmodule_mem_of_cycle31 (D : Cochain.{u,v} R) {a i : ℤ}
    (hi : i ≤ a) (x : D.X i) (hx : D.d i x = 0) :
    x ∈ nativeGoodUpperSubmodule31 D a i := by
  by_cases h : i < a
  · simp only [nativeGoodUpperSubmodule31, if_pos h, Submodule.mem_top]
  · have e : i = a := le_antisymm hi (le_of_not_gt h)
    simpa only [nativeGoodUpperSubmodule31, if_neg h, if_pos e, LinearMap.mem_ker] using hx

theorem nativeGoodUpperSubmodule_d31 (D : Cochain.{u,v} R) (a i : ℤ)
    {x : D.X i} (hx : x ∈ nativeGoodUpperSubmodule31 D a i) :
    D.d i x ∈ nativeGoodUpperSubmodule31 D a (i+1) := by
  by_cases hlt : i+1 < a
  · simp only [nativeGoodUpperSubmodule31, if_pos hlt, Submodule.mem_top]
  · by_cases he : i+1 = a
    · simpa only [nativeGoodUpperSubmodule31, if_neg hlt, if_pos he, LinearMap.mem_ker]
        using D.dd i x
    · rw [nativeGoodUpperSubmodule31, if_neg hlt, if_neg he, Submodule.mem_bot]
      have hi : ¬ i < a := by omega
      by_cases hz : i = a
      · simpa only [nativeGoodUpperSubmodule31, if_neg hi, if_pos hz, LinearMap.mem_ker] using hx
      · have hx₀ : x = 0 := by
          simpa only [nativeGoodUpperSubmodule31, if_neg hi, if_neg hz, Submodule.mem_bot] using hx
        rw [hx₀, map_zero]

def nativeGoodUpperCochain31 (D : Cochain.{u,v} R) (a : ℤ) : Cochain.{u,v} R where
  X i := nativeGoodUpperSubmodule31 D a i
  d i := {
    toFun x := ⟨D.d i x.val, nativeGoodUpperSubmodule_d31 D a i x.property⟩
    map_add' x y := Subtype.ext ((D.d i).map_add x.val y.val)
    map_smul' r x := Subtype.ext ((D.d i).map_smul r x.val) }
  dd i x := Subtype.ext (D.dd i x.val)

def nativeGoodUpperIncl31 (D : Cochain.{u,v} R) (a : ℤ) :
    Chain (nativeGoodUpperCochain31 D a) D where
  app i := (nativeGoodUpperSubmodule31 D a i).subtype
  comm _ _ := rfl

theorem nativeGoodUpperCochain_above31 (D : Cochain.{u,v} R) {a i : ℤ}
    (hi : a < i) : Subsingleton ((nativeGoodUpperCochain31 D a).X i) := by
  refine ⟨fun x y => Subtype.ext ?_⟩
  have hlt : ¬ i < a := not_lt_of_ge (le_of_lt hi)
  have he : i ≠ a := ne_of_gt hi
  have hx : x.val = 0 := by
    simpa only [nativeGoodUpperSubmodule31, if_neg hlt, if_neg he, Submodule.mem_bot] using x.property
  have hy : y.val = 0 := by
    simpa only [nativeGoodUpperSubmodule31, if_neg hlt, if_neg he, Submodule.mem_bot] using y.property
  exact hx.trans hy.symm

variable [IsNoetherianRing R]

def actualNativeGoodUpperBounded31 (C : BoundedCoh R) (a : ℤ) : BoundedCoh R where
  cochain := nativeGoodUpperCochain31 C.cochain a
  finiteTerm i := by
    letI : Module.Finite R (C.cochain.X i) := C.finiteTerm i
    change Module.Finite R (nativeGoodUpperSubmodule31 C.cochain a i)
    infer_instance
  lower := C.lower
  upper := a
  outside i hi := by
    rcases hi with h | h
    · letI : Subsingleton (C.cochain.X i) := C.outside i (Or.inl h)
      exact ⟨fun x y => Subtype.ext (Subsingleton.elim x.val y.val)⟩
    · exact nativeGoodUpperCochain_above31 C.cochain h

def actualNativeGoodUpperBoundedIncl31 (C : BoundedCoh R) (a : ℤ) :
    actualNativeGoodUpperBounded31 C a ⟶ C :=
  nativeGoodUpperIncl31 C.cochain a

#print axioms nativeGoodUpperCochain31
#print axioms nativeGoodUpperIncl31
#print axioms actualNativeGoodUpperBounded31
#print axioms actualNativeGoodUpperBoundedIncl31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
