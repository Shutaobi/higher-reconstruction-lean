import HigherReconstruction.PaperJoins.Sec031OriginalCompletedOddCFSevenDefectDetectedByAllNativeSourceAtoms
import HigherReconstruction.HHAngularCFPairs
import HigherReconstruction.OddRoofDRSelected
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.HHBarMap
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open PolyComparison PolyComparison.Flow Finset
open scoped Classical BigOperators
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
variable {P : Palette k I} {W n : ℕ}
set_option maxHeartbeats 800000

def genuineOddCompleteIncoming31 (U:Word k I→Arrays P) (o:Weight.Labels I) (l v:Word k I) : Arrays P :=
  match l with
  | [a,b] => U (Stage.Shift.binary o a b :: v)
  | _ => 0

/-- Exactly the standard shifted Taylor equation written on the complete odd target,
using the original Koszul sign, original binary source bracket, actual odd Clifford
differential, and all shuffles, including the literal zero-arity uncurved terms. -/
def genuineOddCompleteShiftedLinftyLawAt31 (U:Word k I→Arrays P) (o:Weight.Labels I)
    (z:Fin n→Letter k I) : Prop :=
  let l:=List.ofFn z
  let p:=PolyComparison.Flow.part z
  dAt P .fixed (Stage.Shift.D l+1) (U l) + (2:k)⁻¹ •
    (∑s:Finset (Fin n),Stage.Shift.sign z s • (Weight.χ k (Stage.Shift.D (p s)) •
        br P .fixed (Stage.Shift.D (p s)+1) (Stage.Shift.D (p sᶜ)+1) (U (p s)) (U (p sᶜ)))) =
    ∑s:Finset (Fin n),Stage.Shift.sign z s • genuineOddCompleteIncoming31 U o (p s) (p sᶜ)

omit [Fintype I] [DecidableEq I] [CharZero k] in
private theorem true_completed_part_has_the_same_card31 (z:Fin n→Letter k I) (s:Finset (Fin n)) :
    (PolyComparison.Flow.part z s).length=s.card :=
  by
  rw [PolyComparison.Flow.part,List.length_map]
  exact Stokes.order_card s

/-- This is a degree/sign/arity *identification*, not a second choice of odd lift.
The right-hand side is the native fixed equation on the same original complete arrays. -/
theorem original_complete_odd_defect_iff_literal_shifted_Taylor_law31
    (F:ℕ→Module.End k (Arrays P)) (T:Series P W) (o:Weight.Labels I) (z:Fin n→Letter k I) :
    actualCompletedFixedDefect31 F T o (fun i=>(z i).1+1) (fun i=>(z i).2)=0 ↔
    genuineOddCompleteShiftedLinftyLawAt31 (fun w=>F w.length (Stage.Shift.eval T w)) o z := by
  classical
  let p:=fun i=>(z i).1+1
  let x:=fun i=>(z i).2
  let a:=Stage.Shift.raise ∘ z
  let U (w:Word k I):=F w.length (Stage.Shift.eval T w)
  have degs (s:Finset (Fin n)) : Probe.output p s=Stage.Shift.D (PolyComparison.Flow.part z s)+1 := by
    have h:=Probe.part_grade p x s
    change out (PolyComparison.Flow.part (Stage.Shift.raise ∘ z) s) = Probe.output p s at h
    rw [Stage.Shift.part_at,Stage.Shift.out_raised] at h
    exact h.symm
  have all_deg : Probe.output p univ=Stage.Shift.D (List.ofFn z)+1 := by
    rw [←Probe.all_part z]
    exact degs univ
  have atom : F n (T.U (List.ofFn a))=U (List.ofFn z) := by
    unfold U Stage.Shift.eval
    rw [List.length_ofFn,List.map_ofFn]
  have block (s:Finset (Fin n)) : F s.card (T.U (PolyComparison.Flow.part a s))=U (PolyComparison.Flow.part z s) := by
    unfold U Stage.Shift.eval
    rw [true_completed_part_has_the_same_card31,←Stage.Shift.part_at]
  have inword (l v:Word k I) (len:l.length+v.length=n) :
      F (n-1) (T.incoming o (l.map Stage.Shift.raise) (v.map Stage.Shift.raise)) =
        genuineOddCompleteIncoming31 U o l v := by
    rw [Stage.Shift.pre_at]
    rcases l with _|⟨a₀,_|⟨b,_|⟨c,tail⟩⟩⟩
    · exact map_zero _
    · exact map_zero _
    · change F (n-1) (Stage.Shift.eval T (Stage.Shift.binary o a₀ b :: v))=
        F (Stage.Shift.binary o a₀ b :: v).length _
      have pred : n-1=v.length+1 := by
        simp only [List.length_cons,List.length_nil] at len
        omega
      rw [pred,List.length_cons]
    · exact map_zero _
  have post (s:Finset (Fin n)) :
      koszul a s • actualLiftedFixedPostBlock31 F T p x s=
        Stage.Shift.sign z s • (Weight.χ k (Stage.Shift.D (PolyComparison.Flow.part z s)) •
        br P .fixed (Stage.Shift.D (PolyComparison.Flow.part z s)+1)
          (Stage.Shift.D (PolyComparison.Flow.part z sᶜ)+1)
          (U (PolyComparison.Flow.part z s)) (U (PolyComparison.Flow.part z sᶜ))) := by
    change koszul (Stage.Shift.raise ∘ z) s • (Weight.χ k (Probe.output p s-1) •
        br P .fixed (Probe.output p s) (Probe.output p sᶜ)
        (F s.card (T.U (PolyComparison.Flow.part a s)))
        (F (sᶜ).card (T.U (PolyComparison.Flow.part a sᶜ))))=_
    rw [Stage.Shift.sign_at,block s,block sᶜ,degs s,degs sᶜ,add_sub_cancel_right]
  have merged : F (n-1) (∑s:Finset (Fin n),koszul a s • T.incoming o
         (PolyComparison.Flow.part a s) (PolyComparison.Flow.part a sᶜ)) =
       ∑s:Finset (Fin n),Stage.Shift.sign z s • genuineOddCompleteIncoming31 U o
         (PolyComparison.Flow.part z s) (PolyComparison.Flow.part z sᶜ) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro s _
    have ln:(PolyComparison.Flow.part z s).length+(PolyComparison.Flow.part z sᶜ).length=n := by
      rw [true_completed_part_has_the_same_card31,true_completed_part_has_the_same_card31,
        Finset.card_compl,Fintype.card_fin]
      have h:=Finset.card_le_univ s
      rw [Fintype.card_fin] at h
      omega
    change F (n-1) (koszul (Stage.Shift.raise ∘ z) s • T.incoming o
      (PolyComparison.Flow.part (Stage.Shift.raise ∘ z) s) (PolyComparison.Flow.part (Stage.Shift.raise ∘ z) sᶜ))=_
    rw [map_smul,Stage.Shift.sign_at,Stage.Shift.part_at,Stage.Shift.part_at,inword _ _ ln]
  change (dAt P .fixed (Probe.output p univ) (F n (T.U (List.ofFn a)))+
      (2:k)⁻¹ • (∑s:Finset (Fin n),koszul a s • actualLiftedFixedPostBlock31 F T p x s))-
      F (n-1) (∑s:Finset (Fin n),koszul a s • T.incoming o (PolyComparison.Flow.part a s)
        (PolyComparison.Flow.part a sᶜ))=0 ↔ _
  rw [sub_eq_zero,all_deg,atom,merged,Finset.sum_congr rfl (fun s _=>post s)]
  rfl

#print axioms original_complete_odd_defect_iff_literal_shifted_Taylor_law31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
