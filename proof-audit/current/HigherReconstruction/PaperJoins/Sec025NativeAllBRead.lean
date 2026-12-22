import HigherReconstruction.PaperJoins.Sec025NativeHomotopyNil
import HigherReconstruction.PaperJoins.Sec025NativeHomotopyOuter
import HigherReconstruction.PaperJoins.Sec025NativeHomotopyInnerSlots

noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Frame
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalTower DiagonalDGA PointRecovery.Morita PointRecovery.Morita.Terms
open PointRecovery.Morita.Table PointRecovery.Morita.Table.Walk
open HigherReconstruction.Characteristic.DiagonalBar.Paint.MonoObject
universe u v
variable {k : Type u} {A : Type v} [Field k] {g : A → ℤ}
    {D : RawDG k g} {U : DiagonalDGA.Algebra.{u,max u v} k} (N : Frame D U)

/-- Native read of a single actual insertionSite (including middle=[] for
the comparison sum; RawDG.m rules it out identically). -/
def nativeHit25 (h : TermsAt (Table.single U) (-1)) (l m r : List A) : Letters k A :=
  corestrict (N.nativeHomotopyOp21 h (insertAt g D.m (l,m,r)))

def nativeStart25 (h : TermsAt (Table.single U) (-1)) (l s : List A) : Letters k A :=
  ((splits s).map (fun mr => N.nativeHit25 h l mr.1 mr.2)).sum

def nativeAll25 (h : TermsAt (Table.single U) (-1)) (l s : List A) : Letters k A :=
  ((splits s).map (fun pr => N.nativeStart25 h (l++pr.1) pr.2)).sum

theorem nativeHit_empty25 (h : TermsAt (Table.single U) (-1)) (l r : List A) :
    N.nativeHit25 h l [] r = 0 := by simp [nativeHit25,insertAt,RawDG.m]

private theorem nativeFilterZero25 (h : TermsAt (Table.single U) (-1))
    (l : List A) (vs : List (List A × List A)) :
    ((vs.filter (fun mr => !mr.1.isEmpty)).map
        (fun mr => N.nativeHit25 h l mr.1 mr.2)).sum =
      (vs.map (fun mr => N.nativeHit25 h l mr.1 mr.2)).sum := by
  induction vs with
  | nil => rfl
  | cons mr vs ih =>
    rcases mr with ⟨m,r⟩
    cases m with
    | nil => simp [ih,nativeHit_empty25]
    | cons => simp [ih]

/-- Expand a sum of actual insertions BEFORE changing the finite roster. -/
private theorem nativeFlatRead25 (h : TermsAt (Table.single U) (-1))
    (xs : List (ThreePieces A)) :
    corestrict (N.nativeHomotopyOp21 h ((xs.map (insertAt g D.m)).sum)) =
      (xs.map (fun p => N.nativeHit25 h p.1 p.2.1 p.2.2)).sum := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    rcases p with ⟨l,m,r⟩
    simp only [List.map_cons, List.sum_cons, map_add]
    exact congrArg (fun z => N.nativeHit25 h l m r + z) ih

/-- Actual RawDG.b at a native word, read by the same signed homotopy.
The filtered middle is removed only because its EMPTY contribution is zero. -/
theorem nativeAll_reads_original_b25 (h : TermsAt (Table.single U) (-1)) (w : List A) :
    corestrict (N.nativeHomotopyOp21 h (D.b (word w))) = N.nativeAll25 h [] w := by
  have roster (vs : List (List A × List A)) :
      ((vs.flatMap (fun (l,s) =>
        ((splits s).filter (fun t => !t.1.isEmpty)).map (fun (m,r) => (l,m,r)))).map
          (fun (p : ThreePieces A) => N.nativeHit25 h p.1 p.2.1 p.2.2)).sum =
      (vs.map (fun p => N.nativeStart25 h p.1 p.2)).sum := by
    induction vs with
    | nil => rfl
    | cons pr ps ih =>
      rcases pr with ⟨l,s⟩
      rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]
      exact congrArg (fun z => z + (ps.map (fun p => N.nativeStart25 h p.1 p.2)).sum)
        (by simpa only [List.map_map, Function.comp_def, nativeStart25] using
          N.nativeFilterZero25 h l (splits s))
  rw [RawDG.b, insertionBar_word, N.nativeFlatRead25]
  exact roster (splits w)

#print axioms nativeAll_reads_original_b25
end HigherReconstruction.Characteristic.DiagonalBar.Frame
end
