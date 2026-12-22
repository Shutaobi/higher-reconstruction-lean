import HigherReconstruction.DiagonalSection31CFActualArbitraryWeightMonomialSynthesis31
import HigherReconstruction.DiagonalNormalSingleton

/-! The unfiltered finite sum of the very same signed CF singletons
equals the old actual HKR firstPiece, even at negative or zero weight.
This is a calculation with physical coefficients, not a cohomology comparison. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded.Cut
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.ContactFormal.Series (Poly)
open scoped BigOperators
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable (P : Palette k I) (o : DiscChart.Weight.Labels I)
open HigherReconstruction.OddRoof.DiscChart

theorem signedFirstPieceAtKey31 (W : ℕ) (r d : ℤ) (j : Weight.Key I)
    (h : Weight.deg j.s j.r = d-1) (hWj : r ≤ Weight.wt W j) (t : k) :
    firstPiece P o W r d ⟨keyAtom j t,keyAtom_mem W j t h hWj⟩ =
      t • singleton P o j := by
  let x : Weight.space k I W (d-1) r := ⟨keyAtom j t,keyAtom_mem W j t h hWj⟩
  let y : Weight.space k I W (d-1) r := ⟨keyAtom j 1,keyAtom_mem W j 1 h hWj⟩
  have hxy : x = t • y := by
    apply Subtype.ext
    apply Weight.ext
    intro i
    change Weight.entry i (keyAtom j t) = Weight.entry i (t • keyAtom j (1:k))
    rw [map_smul,entry_keyAtom,entry_keyAtom]
    split <;> simp
  have hy : firstPiece P o W r d y = singleton P o j := by
    funext w
    induction w using List.ofFnRec with
    | h n v =>
      rw [firstPiece_sum P o W y v,singleton_at P o j v]
      change firstSum P o d (keyAtom j (1:k)) v =
        firstSum P o (Weight.deg j.s j.r+1) (keyAtom j (1:k)) v
      rw [show d = Weight.deg j.s j.r+1 by omega]
  change firstPiece P o W r d x = _
  rw [hxy,map_smul,hy]

theorem signedFirstPieceExactMonomialSum31 {W : ℕ} (hW : 1 < W) (d c : ℤ)
    (x : Weight.slice k I W (d-1) c) :
    let y : Weight.space k I W (d-1) c :=
      ⟨x.val,fun j hj => x.property j (fun ht => hj ⟨ht.1,le_of_eq ht.2.symm⟩)⟩
    firstPiece P o W c d y =
      ∑ j ∈ Weight.exactFirstKeys31 I hW (d-1) c, Weight.entry j x.val • singleton P o j := by
  classical
  intro y
  let S := Weight.exactFirstKeys31 I hW (d-1) c
  have hs (j : {i // i ∈ S}) : Weight.Fits (d-1) (fun i => Weight.wt W i = c) j.val :=
    (Weight.mem_exactFirstKeys31 hW (d-1) c j.val).mp j.property
  let q : {i // i ∈ S} → Weight.space k I W (d-1) c := fun j =>
    ⟨keyAtom j.val (Weight.entry j.val x.val),
      keyAtom_mem W j.val _ (hs j).1 (le_of_eq (hs j).2.symm)⟩
  have hq : (∑ j ∈ S.attach,q j) = y := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    change (∑ j ∈ S.attach,keyAtom j.val (Weight.entry j.val x.val)) = x.val
    exact (Finset.sum_attach S (fun j : Weight.Key I => keyAtom j (Weight.entry j x.val))).trans
      (Weight.exactWeightActualMonomials31 hW (d-1) c x)
  rw [← hq,map_sum]
  calc
    (∑ j ∈ S.attach,firstPiece P o W c d (q j)) =
        ∑ j ∈ S.attach,Weight.entry j.val x.val • singleton P o j.val := by
      apply Finset.sum_congr rfl
      intro j _
      exact signedFirstPieceAtKey31 P o W c d j.val (hs j).1 (le_of_eq (hs j).2.symm) _
    _ = _ := Finset.sum_attach S (fun j : Weight.Key I => Weight.entry j x.val • singleton P o j)

#print axioms signedFirstPieceAtKey31
#print axioms signedFirstPieceExactMonomialSum31
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded.Cut
