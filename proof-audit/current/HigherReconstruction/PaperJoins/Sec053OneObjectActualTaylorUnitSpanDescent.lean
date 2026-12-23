import HigherReconstruction.PaperJoins.Sec025COSGenuineColoredUnitQuotient
import HigherReconstruction.HHCOSInput
import HigherReconstruction.PaperJoins.Sec053SameModelOneObjectPositiveRows

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS.OneObjectPresentationPC

open BarTriangular HHBarMap
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21

-- The published colored quotient is in Type 0; here all target DG algebras are
-- quantified in that same universe, including the zero ring.
variable {k J R : Type} [Field k] [Ring R] [Algebra k R]
variable {H : Incidence J PUnit.{1}} (M : Model k J R)
variable {m : Ops k J} (V : Objectwise H M.g (fun _ : PUnit.{1} => M.u) m)
variable {Y : AlgebraDG k} (p : Words k J →ₗ[k] Y.T)

def productAt {i j : PUnit.{1}} (P : Macro H i j) : Y.T :=
  (P.val.map (fun w => p (word w))).prod

private theorem product_paste {i j l : PUnit.{1}} (P : Macro H i j) (T : Macro H j l) :
    productAt (Y:=Y) p (paste P T) = productAt (Y:=Y) p P * productAt (Y:=Y) p T := by
  change ((P.val ++ T.val).map (fun w => p (word w))).prod =
    (P.val.map (fun w => p (word w))).prod * (T.val.map (fun w => p (word w))).prod
  rw [List.map_append, List.prod_append]

private theorem product_block {i j : PUnit.{1}} (w : List J) (path : H.Path i j w) (ne : w ≠ []) :
    productAt (Y:=Y) p (block w path ne) = p (word w) :=
  mul_one _

private theorem product_unit (hp : Taylor M Y.W Y.d p) (j : PUnit.{1}) :
    productAt (Y:=Y) p (_root_.HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21.eta V j) = 1 :=
  (mul_one _).trans hp.unit

private def rawAt (i j : PUnit.{1}) : (Macro H i j →₀ k) →ₗ[k] Y.T :=
  Finsupp.linearCombination k (fun P : Macro H i j => productAt (Y:=Y) p P)

private theorem rawAt_single {i j : PUnit.{1}} (P : Macro H i j) (c : k) :
    rawAt (H:=H) (Y:=Y) p i j (Finsupp.single P c) = c • productAt (Y:=Y) p P :=
  Finsupp.linearCombination_single (v:=fun T : Macro H i j => productAt (Y:=Y) p T) k c P

/-- The *actual* two-relation unitSpan is killed by evaluating every block,
with its two composable contexts, on the same strictly unital Taylor map. -/
theorem originalTaylorUnitSpan_le53 (hp : Taylor M Y.W Y.d p) (i j : PUnit.{1}) :
    unitSpan V i j ≤ LinearMap.ker (rawAt (H:=H) (Y:=Y) p i j) := by
  apply Submodule.span_le.mpr
  intro x hx
  change Rel V i j x at hx
  change rawAt (H:=H) (Y:=Y) p i j x = 0
  cases hx with
  | unit t P T =>
      simp only [map_sub, rawAt_single, one_smul, product_paste, product_unit (Y:=Y) M V p hp,
        mul_one, sub_self]
  | marked s t P T w path ne long v hit =>
      have hz : p (word w) = 0 := hp.strict w hit long
      simp only [rawAt_single, one_smul, product_paste, product_block, hz, mul_zero, zero_mul]

/-- No HomBasis or nontriviality is needed on the target, and the source
is the same unit quotient, not a new quotient on a freely chosen vector space. -/
def originalTaylorQuotRead53 (hp : Taylor M Y.W Y.d p) (i j : PUnit.{1}) :
    ((Macro H i j →₀ k) ⧸ unitSpan V i j) →ₗ[k] Y.T :=
  (unitSpan V i j).liftQ (rawAt (H:=H) (Y:=Y) p i j) (originalTaylorUnitSpan_le53 (Y:=Y) M V p hp i j)

theorem originalTaylorQuotRead_cls53 (hp : Taylor M Y.W Y.d p) {i j : PUnit.{1}} (P : Macro H i j) :
    originalTaylorQuotRead53 (Y:=Y) M V p hp i j (cls V P) = productAt (Y:=Y) p P := by
  change rawAt (H:=H) (Y:=Y) p i j (Finsupp.single P 1) = _
  rw [rawAt_single, one_smul]

theorem originalTaylorQuotRead_unique53 (hp : Taylor M Y.W Y.d p) (i j : PUnit.{1})
    (L : ((Macro H i j →₀ k) ⧸ unitSpan V i j) →ₗ[k] Y.T)
    (onMacro : ∀ P : Macro H i j, L (cls V P) = productAt (Y:=Y) p P) :
    L = originalTaylorQuotRead53 (Y:=Y) M V p hp i j := by
  let q := (unitSpan V i j).mkQ
  have eqL : L.comp q = (originalTaylorQuotRead53 (Y:=Y) M V p hp i j).comp q := by
    apply Finsupp.lhom_ext
    intro P c
    have sc : Finsupp.single P c = c • Finsupp.single P (1:k) := by
      rw [Finsupp.smul_single', mul_one]
    rw [sc, map_smul, map_smul]
    exact congrArg (fun z : Y.T => c • z)
      ((onMacro P).trans (originalTaylorQuotRead_cls53 (Y:=Y) M V p hp P).symm)
  apply LinearMap.ext
  intro z
  obtain ⟨x, rfl⟩ := (unitSpan V i j).mkQ_surjective z
  exact LinearMap.congr_fun eqL x

/-- Naturality on *all* products of blocks, for every strict dg target map.
In particular the value on any one-block word is the postcomposed old row. -/
theorem originalTaylorPost_product53 {Z : AlgebraDG k}
    (g : DGSide.StrictDG Y.W Y.d Z.W Z.d) {i j : PUnit.{1}} (P : Macro H i j) :
    productAt (Y:=Z) (g.alg.toLinearMap.comp p) P = g.alg (productAt (Y:=Y) p P) := by
  have each (s : List (List J)) :
      (s.map (fun w => (g.alg.toLinearMap.comp p) (word w))).prod =
        g.alg ((s.map (fun w => p (word w))).prod) := by
    induction s with
    | nil => exact (map_one g.alg).symm
    | cons b bs ih =>
        change g.alg (p (word b)) * _ = g.alg (p (word b) * _)
        exact (congrArg (fun z : Z.T => g.alg (p (word b)) * z) ih).trans (g.alg.map_mul _ _).symm
  exact each P.val

/-- Specialization to the *specified* one-object M and its own unit quotient.
Use M := originalPeifferMinimal51 W F and hm := F.minimal.unary in §5.3. -/
def originalChosenTaylorLift53 (hm : ∀ a, M.m [a] = 0) (hp : Taylor M Y.W Y.d p) :
    ((Macro (OneNativeObject.incidence J) PUnit.unit PUnit.unit →₀ k) ⧸
      unitSpan (OneNativeObject.objectwise M hm) PUnit.unit PUnit.unit) →ₗ[k] Y.T :=
  originalTaylorQuotRead53 (Y:=Y) M (OneNativeObject.objectwise M hm) p hp PUnit.unit PUnit.unit

theorem originalChosenTaylorLift_word53 (hm : ∀ a, M.m [a] = 0) (hp : Taylor M Y.W Y.d p)
    (w : List J) (hw : (OneNativeObject.incidence J).Path PUnit.unit PUnit.unit w) (ne : w ≠ []) :
    originalChosenTaylorLift53 (Y:=Y) M p hm hp (cls (OneNativeObject.objectwise M hm) (block w hw ne)) =
      p (word w) :=
  (originalTaylorQuotRead_cls53 (Y:=Y) M (OneNativeObject.objectwise M hm) p hp (block w hw ne)).trans
    (product_block (Y:=Y) p w hw ne)

#print axioms originalChosenTaylorLift_word53
#print axioms originalTaylorUnitSpan_le53
#print axioms originalTaylorQuotRead_cls53
#print axioms originalTaylorQuotRead_unique53
#print axioms originalTaylorPost_product53
end HigherReconstruction.HHPrimitive.COS.OneObjectPresentationPC
end