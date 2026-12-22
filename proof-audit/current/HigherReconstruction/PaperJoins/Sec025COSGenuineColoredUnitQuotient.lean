import HigherReconstruction.LQProof
import HigherReconstruction.DiagonalBRTVLiteralCOSSourceBlockDifferential21
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Homwise presentation of the colored strict-unit quotient. Its basis is
the original block list, with the original endpoints, not a unital map out
of the uncolored free algebra. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical
variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}

/-- Native block order: Macro H i j represents maps from j to i. -/
abbrev Macro (H : Incidence A O) (i j : O) :=
  {p : List (List A) // (∀ b ∈ p, b ≠ []) ∧ H.Path i j p.flatten}

def empty (H : Incidence A O) (i : O) : Macro H i i := ⟨[],by simp,.nil i⟩

def block {i j : O} (w : List A) (hp : H.Path i j w) (ne : w ≠ []) : Macro H i j := by
  refine ⟨[w],?_,by simpa using hp⟩
  intro b hb
  rcases List.mem_singleton.mp hb with rfl
  exact ne

def paste {i j l : O} (P : Macro H i j) (T : Macro H j l) : Macro H i l := by
  refine ⟨P.val ++ T.val,?_,?_⟩
  · intro b hb
    exact (List.mem_append.mp hb).elim (P.property.1 b) (T.property.1 b)
  · simpa only [List.flatten_append] using (path_join P.property.2 T.property.2)

def arrow {i j : O} (a : HomLabel H i j) : Macro H i j :=
  block [a.val] (.cons a.property.1 a.property.2 (.nil j)) (by simp)

def eta (W : Objectwise H g u m) (j : O) : Macro H j j :=
  block [u j] (.cons (W.unit_src j) (W.unit_tgt j) (.nil j)) (by simp)

/-- Read only a fixed colored Hom in the genuine pre-unit raw algebra.
Instantiating e with originalCOSDegreeLabel21 g is the original h-table. -/
def bareRead {J : ℤ → Type} (k : Type) [Field k] (e : A → Sigma J)
    {i j : O} (P : Macro H i j) : COSLift.RawBlockAlgebra21 k J :=
  (P.val.map (fun b => COSLift.bareCobOneBlock21 k (b.map e))).prod

theorem bareRead_paste {J : ℤ → Type} (e : A → Sigma J) {i j l : O}
    (P : Macro H i j) (T : Macro H j l) :
    bareRead k e (paste P T) = bareRead k e P * bareRead k e T := by
  change ((P.val ++ T.val).map (fun b => COSLift.bareCobOneBlock21 k (b.map e))).prod =
    (P.val.map (fun b => COSLift.bareCobOneBlock21 k (b.map e))).prod *
    (T.val.map (fun b => COSLift.bareCobOneBlock21 k (b.map e))).prod
  rw [List.map_append,List.prod_append]

def bareLinear {J : ℤ → Type} (k : Type) [Field k] (e : A → Sigma J) (i l : O) :
    (Macro H i l →₀ k) →ₗ[k] COSLift.RawBlockAlgebra21 k J :=
  Finsupp.linearCombination k (fun p : Macro H i l => bareRead k e p)

/-- Both kinds of generating relation, with all and only composable
left and right contexts. No assumptions on the differential enter. -/
inductive Rel (W : Objectwise H g u m) (i l : O) : (Macro H i l →₀ k) → Prop where
  | unit (j : O) (P : Macro H i j) (T : Macro H j l) :
      Rel W i l (Finsupp.single (paste (paste P (eta W j)) T) 1 -
        Finsupp.single (paste P T) 1)
  | marked (s t : O) (P : Macro H i s) (T : Macro H t l) (w : List A)
      (hp : H.Path s t w) (ne : w ≠ []) (long : 2 ≤ w.length) (v : O) (hit : u v ∈ w) :
      Rel W i l (Finsupp.single (paste (paste P (block w hp ne)) T) 1)

def unitSpan (W : Objectwise H g u m) (i l : O) : Submodule k (Macro H i l →₀ k) :=
  Submodule.span k {x | Rel W i l x}

def cls (W : Objectwise H g u m) {i l : O} (P : Macro H i l) :
    (Macro H i l →₀ k) ⧸ unitSpan W i l :=
  (unitSpan W i l).mkQ (Finsupp.single P 1)

/-- A local unit in its own block is erased between arbitrary original
composable paths, including mixed Homs, never across a wrong vertex. -/
theorem erase_middle (W : Objectwise H g u m) {i j l : O}
    (P : Macro H i j) (T : Macro H j l) :
    cls W (paste (paste P (eta W j)) T) = cls W (paste P T) :=
  (Submodule.Quotient.eq (unitSpan W i l)).mpr (Submodule.subset_span (Rel.unit (W:=W) j P T))

theorem eta_is_local_empty (W : Objectwise H g u m) (j : O) :
    cls W (eta W j) = cls W (empty H j) :=
  erase_middle W (empty H j) (empty H j)

def markedTriple {i j l : O} (W : Objectwise H g u m)
    (a : HomLabel H i j) (b : HomLabel H j l) : Macro H i l :=
  block [a.val,u j,b.val] (.cons a.property.1 a.property.2
    (.cons (W.unit_src j) (W.unit_tgt j) (.cons b.property.1 b.property.2 (.nil l)))) (by simp)

/-- Distinguish the three-block product with a local identity from the
single three-letter generator that contains that same mark. -/
theorem mixed_original_unit (W : Objectwise H g u m) {i j l : O}
    (a : HomLabel H i j) (b : HomLabel H j l) :
    cls W (paste (paste (arrow a) (eta W j)) (arrow b)) = cls W (paste (arrow a) (arrow b)) ∧
      cls W (markedTriple W a b) = 0 := by
  refine ⟨erase_middle W _ _,?_⟩
  apply (Submodule.Quotient.mk_eq_zero (unitSpan W i l)).mpr
  apply Submodule.subset_span
  have hp : H.Path i l [a.val,u j,b.val] := .cons a.property.1 a.property.2
    (.cons (W.unit_src j) (W.unit_tgt j) (.cons b.property.1 b.property.2 (.nil l)))
  exact Rel.marked (W:=W) i l (empty H i) (empty H l) [a.val,u j,b.val] hp
    (by simp) (by change (2 : ℕ) ≤ 3; decide) j (by simp)

#print axioms bareRead_paste
#print axioms eta_is_local_empty
#print axioms erase_middle
#print axioms mixed_original_unit
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
end
