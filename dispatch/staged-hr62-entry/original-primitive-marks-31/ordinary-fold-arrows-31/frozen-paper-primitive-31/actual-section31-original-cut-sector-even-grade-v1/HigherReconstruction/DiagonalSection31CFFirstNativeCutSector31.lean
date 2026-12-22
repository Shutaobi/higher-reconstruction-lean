import HigherReconstruction.OddRoofWeight
import HigherReconstruction.OddRoofBrace

/-! Exterior sectors of the original ordered three-part cuts. Only
Laurent labels may be changed; the stripped list is preserved literally.
The sector equation includes empty cuts and uses the same ordered cut on
both sides, not a new enumeration of mixed terms. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof
open HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.BarTriangular
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
variable (P : Palette k I)

theorem printedCFFirstSectorSameStripped31 {w v : List (P.S × ℤ)} {y y' : P.S × ℤ}
    (hw : w.map Prod.fst = v.map Prod.fst) (hy : y.1 = y'.1) :
    Taylor.changeExt P w y = Taylor.changeExt P v y' := by
  have hd : degree (Taylor.exterior P) w = degree (Taylor.exterior P) v := by
    have q := congrArg (fun s : List P.S => (s.map fun i => (P.size i:ℤ)).sum) hw
    simpa only [Taylor.exterior,degree,List.map_map,Function.comp_def] using q
  have hb : Taylor.exterior P y = Taylor.exterior P y' :=
    congrArg (fun i : P.S => (P.size i:ℤ)) hy
  rw [Taylor.changeExt,Taylor.changeExt,hd,hb]

theorem printedCFFirstNativeCutSector31 {w l m r : List (P.S × ℤ)} {z z' y y' : P.S × ℤ}
    (hc : (l,m,r) ∈ allCuts w) (hz : z.1 = z'.1) (hy : y.1 = y'.1) :
    (l.map Prod.fst,m.map Prod.fst,r.map Prod.fst) ∈ allCuts (w.map Prod.fst) ∧
      Taylor.changeExt P w y' =
        Taylor.changeExt P m z + Taylor.changeExt P (l ++ z'::r) y := by
  refine ⟨?_,?_⟩
  · rw [cuts_map]
    exact List.mem_map.mpr ⟨(l,m,r),hc,rfl⟩
  · have hbase : Taylor.changeExt P w y =
        Taylor.changeExt P m z + Taylor.changeExt P (l ++ z::r) y := by
      rw [← cuts_eq hc]
      have hr : degree (Taylor.exterior P) (z::r) =
          Taylor.exterior P z + degree (Taylor.exterior P) r := rfl
      simp only [Taylor.changeExt,degree_append,hr]
      ring
    have hword : (l ++ z::r).map Prod.fst = (l ++ z'::r).map Prod.fst := by
      simp only [List.map_append,List.map_cons,hz]
    exact (printedCFFirstSectorSameStripped31 P rfl hy.symm).trans
      (hbase.trans (congrArg (fun n : ℤ => Taylor.changeExt P m z+n)
        (printedCFFirstSectorSameStripped31 P hword rfl)))

#print axioms printedCFFirstSectorSameStripped31
#print axioms printedCFFirstNativeCutSector31
end HigherReconstruction.ContactFormal.HKR.CF
