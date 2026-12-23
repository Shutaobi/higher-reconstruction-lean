import HigherReconstruction.PaperJoins.Sec053OneObjectActualTaylorUnitSpanDescent
import HigherReconstruction.PaperJoins.Sec025OriginalCobarDGCategory

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS.OneObjectPresentationPC

open BarTriangular HHBarMap
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
open scoped BigOperators

variable {k J R : Type} [Field k] [Ring R] [Algebra k R]
variable {H : Incidence J PUnit.{1}} (M : Model k J R)
variable {m : Ops k J} (V : Objectwise H M.g (fun _ : PUnit.{1} => M.u) m)
variable {Y : AlgebraDG k} (p : Words k J →ₗ[k] Y.T) (hp : Taylor M Y.W Y.d p)

private theorem linearExtOnMacros (i j : PUnit.{1})
    (L G : ((Macro H i j →₀ k) ⧸ unitSpan V i j) →ₗ[k] Y.T)
    (each : ∀ P : Macro H i j, L (cls V P) = G (cls V P)) : L = G := by
  let q := (unitSpan V i j).mkQ
  have h : L.comp q = G.comp q := by
    apply Finsupp.lhom_ext
    intro P c
    have scale : Finsupp.single P c = c • Finsupp.single P (1:k) := by
      rw [Finsupp.smul_single', mul_one]
    rw [scale, map_smul, map_smul]
    exact congrArg (fun y : Y.T => c • y) (each P)
  apply LinearMap.ext
  intro x
  obtain ⟨a, rfl⟩ := (unitSpan V i j).mkQ_surjective x
  exact LinearMap.congr_fun h a

private theorem quotientPasteOnMacros {i j t : PUnit.{1}} (P : Macro H i j) (T : Macro H j t) :
    actualOriginalQuotPaste21 V i j t (cls V P) (cls V T) = cls V (paste P T) := by
  unfold cls
  rw [actualOriginalQuotPaste_mk21]
  apply congrArg (unitSpan V i t).mkQ
  change (Finsupp.linearCombination k (fun A : Macro H i j =>
    Finsupp.lmapDomain k k (fun B : Macro H j t => paste A B)) (Finsupp.single P 1))
    (Finsupp.single T 1) = Finsupp.single (paste P T) 1
  rw [Finsupp.linearCombination_single, LinearMap.smul_apply, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, one_smul]

/-- The actual unital quotient reader respects the already-defined original paste
on arbitrary quotient elements, not just a factorization on generators. -/
theorem originalTaylorQuotRead_paste53 (i j t : PUnit.{1})
    (x : (Macro H i j →₀ k) ⧸ unitSpan V i j)
    (y : (Macro H j t →₀ k) ⧸ unitSpan V j t) :
    originalTaylorQuotRead53 (Y:=Y) M V p hp i t (actualOriginalQuotPaste21 V i j t x y) =
      originalTaylorQuotRead53 (Y:=Y) M V p hp i j x *
        originalTaylorQuotRead53 (Y:=Y) M V p hp j t y := by
  let L := originalTaylorQuotRead53 (Y:=Y) M V p hp
  let U := actualOriginalQuotPaste21 V i j t
  have atom (P : Macro H i j) (T : Macro H j t) :
      L i t (U (cls V P) (cls V T)) = L i j (cls V P) * L j t (cls V T) := by
    change originalTaylorQuotRead53 (Y:=Y) M V p hp i t
      (actualOriginalQuotPaste21 V i j t (cls V P) (cls V T)) = _
    rw [quotientPasteOnMacros (M:=M) V P T]
    change originalTaylorQuotRead53 (Y:=Y) M V p hp i t (cls V (paste P T)) =
      originalTaylorQuotRead53 (Y:=Y) M V p hp i j (cls V P) *
      originalTaylorQuotRead53 (Y:=Y) M V p hp j t (cls V T)
    rw [originalTaylorQuotRead_cls53, originalTaylorQuotRead_cls53, originalTaylorQuotRead_cls53]
    change ((P.val ++ T.val).map (fun w => p (word w))).prod =
      (P.val.map (fun w => p (word w))).prod * (T.val.map (fun w => p (word w))).prod
    rw [List.map_append, List.prod_append]
  have fixed (T : Macro H j t) :
      (L i t).comp (U.flip (cls V T)) =
        (LinearMap.mulRight k (L j t (cls V T))).comp (L i j) := by
    apply linearExtOnMacros (M:=M) (Y:=Y) V i j
    intro P
    exact atom P T
  have fixed' : (L i t).comp (U x) =
      (LinearMap.mulLeft k (L i j x)).comp (L j t) := by
    apply linearExtOnMacros (M:=M) (Y:=Y) V j t
    intro T
    exact LinearMap.congr_fun (fixed T) x
  exact LinearMap.congr_fun fixed' y

theorem originalTaylorQuotRead_one53 (i : PUnit.{1}) :
    originalTaylorQuotRead53 (Y:=Y) M V p hp i i (cls V (empty H i)) = 1 :=
  originalTaylorQuotRead_cls53 (Y:=Y) M V p hp (empty H i)

/-- The degree check uses the *native* family of integer submodules. -/
theorem originalTaylorQuotRead_grade53 (i j : PUnit.{1}) (n : ℤ)
    {x : (Macro H i j →₀ k) ⧸ unitSpan V i j} (hx : x ∈ originalCobarSlice21 V i j n) :
    originalTaylorQuotRead53 (Y:=Y) M V p hp i j x ∈ Y.W n := by
  classical
  have blockList (ws : List (List J)) :
      (ws.map (fun w => p (word w))).prod ∈ Y.W (degree (fun w : List J => degree M.g w+1) ws) := by
    induction ws with
    | nil => exact Y.valid.unit
    | cons w ws ih => exact Y.valid.product (hp.grade w) ih
  obtain ⟨a, ha, rfl⟩ := hx
  let L := (originalTaylorQuotRead53 (Y:=Y) M V p hp i j).comp (unitSpan V i j).mkQ
  change L a ∈ Y.W n
  have expansion : (∑ P ∈ a.support, Finsupp.single P (a P)) = a := Finsupp.sum_single a
  rw [← expansion, map_sum]
  apply (Y.W n).sum_mem
  intro P hP
  have hd : macroIntDegree21 M.g P = n := (Finsupp.mem_supported k _).mp ha hP
  have scale : Finsupp.single P (a P) = a P • Finsupp.single P (1:k) := by
    rw [Finsupp.smul_single', mul_one]
  rw [scale, map_smul]
  apply (Y.W n).smul_mem
  change originalTaylorQuotRead53 (Y:=Y) M V p hp i j (cls V P) ∈ Y.W n
  rw [originalTaylorQuotRead_cls53, ← hd]
  exact blockList P.val

#print axioms originalTaylorQuotRead_paste53
#print axioms originalTaylorQuotRead_one53
#print axioms originalTaylorQuotRead_grade53
end HigherReconstruction.HHPrimitive.COS.OneObjectPresentationPC
end