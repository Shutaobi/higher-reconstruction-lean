import HigherReconstruction.DiagonalWalkMappedScanRows31
import HigherReconstruction.DiagonalWalkMappedScanSlotConsRead31

/-! The three lists produced by the native recursive suffix scan
sum to the corresponding vector of actual faces over every
canonical native slot. The cons step joins the proved head and
successor reads by the genuine native position equivalence. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open scoped BigOperators
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}
variable {x y z₀ : S} {z : T} {p r n : ℤ}

def NativeMappedScanFaceRows31.sums31 {A : Type v} [AddMonoid A] (R : NativeMappedScanFaceRows31 A) :
    A × A × A :=
  (R.unaryRows.sum,R.binaryRows.sum,R.terminalRows.sum)

private theorem nativeMappedWalkFaceRows_consSums31 (F : L.Embedding M) (f : TermsAt M r)
    (a : (L.hom y z₀).X p) (U : Table.Walk L x y) (V : Table.Walk M (F.obj z₀) z)
    (h : V.deg+((Table.Walk.cons a U).map F).deg+r+1=n)
    (h' : (V.append (.cons (F.push y z₀ p a) (Table.Walk.nil (L:=M) (F.obj y)))).deg+
        (U.map F).deg+r+1=n) :
    (nativeMappedWalkFaceRows31 F f (.cons a U) V h).sums31 =
      nativeScanFaceValue31 f V (F.push y z₀ p a) (U.map F) h +
      (nativeMappedWalkFaceRows31 F f U
        (V.append (.cons (F.push y z₀ p a) (Table.Walk.nil (L:=M) (F.obj y)))) h').sums31 := by
  let b := F.push y z₀ p a
  let W := U.map F
  let P := V.append (.cons b (Table.Walk.nil (L:=M) (F.obj y)))
  let R := nativeFollowingFaceRows31 f V b W h
  let Q := nativeMappedWalkFaceRows31 F f U P h'
  change ((inside f V b W h :: Q.unaryRows).sum,
      (R.1++Q.binaryRows).sum,(R.2++Q.terminalRows).sum) =
    (inside f V b W h+Q.unaryRows.sum,R.1.sum+Q.binaryRows.sum,R.2.sum+Q.terminalRows.sum)
  simp only [List.sum_cons,List.sum_append]

theorem nativeMappedWalkFaceRows_sum_slots31 (F : L.Embedding M) (f : TermsAt M r)
    (U : Table.Walk L x y) (V : Table.Walk M (F.obj y) z)
    (h : V.deg+(U.map F).deg+r+1=n) :
    (nativeMappedWalkFaceRows31 F f U V h).sums31 =
      ∑ i : Fin (nativeHochWalkLength31 U),
        nativeMappedScanSlotValue31 F f (nativeHochWalkSlotAt31 U i) V h := by
  classical
  revert V h
  induction U with
  | nil =>
    intro V h
    have hsum : (∑ i : Fin (nativeHochWalkLength31 (Table.Walk.nil (L:=L) x)),
        nativeMappedScanSlotValue31 F f (nativeHochWalkSlotAt31 (Table.Walk.nil x) i) V h) = 0 :=
      Finset.sum_eq_zero (fun i _ => Fin.elim0 (show Fin 0 from i))
    exact hsum.symm
  | @cons y₀ z₁ q a U ih =>
    intro V h
    let P := V.append (.cons (F.push y₀ z₁ q a) (Table.Walk.nil (L:=M) (F.obj y₀)))
    have hP : P.deg+(U.map F).deg+r+1=n := by
      have h₀ : V.deg+(q-1+(U.map F).deg)+r+1=n := h
      dsimp only [P]
      rw [deg_append,deg_cons,deg_nil]
      omega
    let Q := fun i : Fin (nativeHochWalkLength31 (.cons a U)) =>
      nativeMappedScanSlotValue31 F f (nativeHochWalkSlotAt31 (.cons a U) i) V h
    have hS : (∑ i, Q i) = Q (nativeHochWalkConsHeadIndex31 a U) +
        ∑ i : Fin (nativeHochWalkLength31 U), Q (nativeHochWalkConsTailIndex31 a U i) := by
      calc
        _ = ∑ i : Option (Fin (nativeHochWalkLength31 U)),
            Q ((nativeHochWalkConsIndexEquiv31 a U) i) :=
          (Equiv.sum_comp (nativeHochWalkConsIndexEquiv31 a U) Q).symm
        _ = _ := by
          rw [Fintype.sum_option]
          rfl
    calc
      _ = nativeScanFaceValue31 f V (F.push y₀ z₁ q a) (U.map F) h +
          (nativeMappedWalkFaceRows31 F f U P hP).sums31 :=
        nativeMappedWalkFaceRows_consSums31 F f a U V h hP
      _ = Q (nativeHochWalkConsHeadIndex31 a U) +
          ∑ i : Fin (nativeHochWalkLength31 U),
            nativeMappedScanSlotValue31 F f (nativeHochWalkSlotAt31 U i) P hP :=
        congrArg₂ (·+·) (nativeMappedScanSlotValue_head31 F f a U V h).symm (ih P hP)
      _ = Q (nativeHochWalkConsHeadIndex31 a U) +
          ∑ i : Fin (nativeHochWalkLength31 U), Q (nativeHochWalkConsTailIndex31 a U i) := by
        apply congrArg (fun z => Q (nativeHochWalkConsHeadIndex31 a U)+z)
        apply Finset.sum_congr rfl
        intro i hi
        exact (nativeMappedScanSlotValue_tail31 F f a U V i h hP).symm
      _ = _ := hS.symm

#print axioms nativeMappedWalkFaceRows_sum_slots31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
