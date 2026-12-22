import HigherReconstruction.DiagonalWalkMappedScanRowsCanonicalSum31

/-! Pass from the exact vector of unary, binary, and terminal
rows to the scalar of the whole original scan. The canonical
finite positions are unchanged. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open scoped BigOperators
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}
variable {x y : S} {z : T} {r n : ℤ}

def nativeScanFaceVectorTotal31 {A : Type v} [AddCommMonoid A] : (A × A × A) →+ A where
  toFun v := v.1+v.2.1+v.2.2
  map_zero' := by simp
  map_add' x y := by
    change (x.1+y.1)+(x.2.1+y.2.1)+(x.2.2+y.2.2) =
      (x.1+x.2.1+x.2.2)+(y.1+y.2.1+y.2.2)
    abel

theorem nativeMappedScan_eq_slotTotal_sum31 (F : L.Embedding M) (f : TermsAt M r)
    (U : Table.Walk L x y) (V : Table.Walk M (F.obj y) z)
    (h : V.deg+(U.map F).deg+r+1=n) :
    scan f V (U.map F) h =
      ∑ i : Fin (nativeHochWalkLength31 U),
        nativeScanFaceVectorTotal31 (nativeMappedScanSlotValue31 F f (nativeHochWalkSlotAt31 U i) V h) := by
  calc
    _ = nativeScanFaceVectorTotal31 ((nativeMappedWalkFaceRows31 F f U V h).sums31) :=
      scan_eq_nativeMappedFaceRows31 F f U V h
    _ = nativeScanFaceVectorTotal31 (∑ i : Fin (nativeHochWalkLength31 U),
          nativeMappedScanSlotValue31 F f (nativeHochWalkSlotAt31 U i) V h) :=
      congrArg (fun v => nativeScanFaceVectorTotal31 v) (nativeMappedWalkFaceRows_sum_slots31 F f U V h)
    _ = _ := map_sum nativeScanFaceVectorTotal31 _ _

def nativeWalkLiteralEmbedding31 (L : Table.{u,v,w} k S) : L.Embedding L :=
  ⟨(fun x : S => x),L.identity⟩

theorem nativeWalkLiteralEmbedding_map31 (W : Table.Walk L x y) :
    W.map (nativeWalkLiteralEmbedding31 L) = W := by
  induction W with
  | nil => rfl
  | cons a W ih => exact congrArg (fun w => Table.Walk.cons a w) ih

#print axioms nativeMappedScan_eq_slotTotal_sum31
#print axioms nativeWalkLiteralEmbedding_map31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
