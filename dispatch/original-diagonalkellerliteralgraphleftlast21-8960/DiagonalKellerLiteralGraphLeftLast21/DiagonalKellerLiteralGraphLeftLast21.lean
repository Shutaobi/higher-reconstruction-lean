import HigherReconstruction.DiagonalKellerLiteralGraphPureLeftPrefix21
import HigherReconstruction.DiagonalWalkRawDiff31

/-! The sole A→mixed connecting contribution is the actual last face.
The arbitrary preceding walk is scanned without changing the last
arrow. This is the same original signed differential, not a new bar. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}
  (F : L.Embedding M)

theorem literalGraphStartsRightZero_rhs_last21 {b : T} {y z : S ⊕ T} {p r n : ℤ}
    (f : TermsAt (glue F) r) (hf : LiteralGraphStartsRightZero21 F f)
    (v : Walk (glue F) y z) (a : ((glue F).hom (.inr b) y).X p)
    (h : v.deg+(p-1+0)+r+1=n) :
    rhs f (v.append (cons a (Walk.nil (L:=glue F) (Sum.inr b : S ⊕ T))))
      (by rw [deg_append,deg_cons,deg_nil]; exact h) = finalFace f v a h := by
  let s := cons (L:=glue F) a (Walk.nil (L:=glue F) (Sum.inr b : S ⊕ T))
  have hs : v.deg+s.deg+r+1=n := h
  have hfull : (v.append s).deg+r+1=n := by rw [deg_append]; exact hs
  have hnil : (Walk.nil (L:=glue F) z).deg+v.deg+s.deg+r+1=n := by
    rw [deg_nil,zero_add]
    exact hs
  have hsplit := ordinaryWalk_scan_append_split21 (n:=n) f (.nil z) v s hnil
  have hpre : ordinaryWalkScanPrefix21 f (.nil z) v s (n:=n)
      (by rwa [deg_nil,zero_add])=0 :=
    literalGraphStartsRightZero_scanPrefix21 F f hf a (Walk.nil (L:=glue F) (Sum.inr b : S ⊕ T)) v (.nil z) _
  have hend : scan f v s hs = finalFace f v a h := by
    dsimp only [s]
    rw [scan_cons,literalGraphStartsRightZero_inside21 F f hf,following_nil,scan_nil,
      zero_add,add_zero]
  change front f (v.append s) hfull +
    scan f (.nil z) (v.append s) (by rwa [deg_nil,zero_add]) = finalFace f v a h
  calc
    _ = scan f (.nil z) (v.append s) (by rwa [deg_nil,zero_add]) := by
      rw [literalGraphStartsRightZero_front21 F f hf,zero_add]
    _ = ordinaryWalkScanPrefix21 f (.nil z) v s hnil + scan f v s hs := by
      simpa only [Walk.append_nil] using hsplit
    _ = _ := by rw [hpre,zero_add,hend]

theorem literalGraphStartsRightZero_rawDiff_last21 {b : T} {y z : S ⊕ T} {p r n : ℤ}
    (f : RawTerms31 (glue F) r) (hf : LiteralGraphStartsRightZero21 F (rawCoeff31 f))
    (v : Walk (glue F) y z) (a : ((glue F).hom (.inr b) y).X p)
    (h : v.deg+(p-1+0)+r=n) :
    let W := v.append (cons a (Walk.nil (L:=glue F) (Sum.inr b : S ⊕ T)))
    rawCoeff31 (rawDiff31 (glue F) r f) W (n:=n+1)
      (by change (v.append (cons a (Walk.nil (L:=glue F) (Sum.inr b : S ⊕ T)))).deg+(r+1)=n+1
          rw [deg_append,deg_cons,deg_nil]; omega) =
      -finalFace (rawCoeff31 f) v a (congrArg (·+1) h) := by
  intro W
  have hW : W.deg+r=n := by dsimp only [W]; rw [deg_append,deg_cons,deg_nil]; exact h
  have hz : rawCoeff31 f W (n:=n) hW = 0 := hf W hW
  have hd : ((glue F).hom (Sum.inr b) z).d n (rawCoeff31 f W hW) = 0 :=
    (congrArg (((glue F).hom (Sum.inr b) z).d n) hz).trans (map_zero _)
  refine (rawDiff31_read W hW f).trans ?_
  calc
    _ = 0 - rhs (rawCoeff31 f) W (congrArg (·+1) hW) :=
      congrArg (fun c : ((glue F).hom (Sum.inr b) z).X (n+1) =>
        c - rhs (rawCoeff31 f) W (congrArg (·+1) hW)) hd
    _ = _ := (zero_sub _).trans (congrArg (fun c : ((glue F).hom (Sum.inr b) z).X (n+1) => -c)
      (literalGraphStartsRightZero_rhs_last21 F (rawCoeff31 f) hf v a (congrArg (·+1) h)))

#print axioms literalGraphStartsRightZero_rhs_last21
#print axioms literalGraphStartsRightZero_rawDiff_last21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
