import HigherReconstruction.HRMarkedGraphPrismUnaryColumns
import HigherReconstruction.HRMarkedGraphPrismMergeColumns
import HigherReconstruction.HRMarkedGraphPrismRearSum

/-!
# Exact relative scan on the original input words

The original input-variable differential with mixed output
splits into the same literal unary/merge/rear slots. In the
last-arrow case the relative rear scan retains only the real
terminal action. No graphical or native comparison is used.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk
universe u v w s
variable {k : Type u} [Field k] {S : Type w} {T : Type s}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T} (F : L.Embedding M)
  {x y z d e : S} {p r n : ℤ}
set_option maxHeartbeats 4600000
set_option maxRecDepth 8150

def auditPrismRelativeRearFace (f : TermsAt (glue F) r) (v : Walk L y z) (a : (L.hom d y).X p)
    (u : Walk L x d) : v.deg+(p-1+u.deg)+r=n → (M.hom (F.obj x) (F.obj z)).X n :=
  Walk.rec (motive:=fun d u => (L.hom d y).X p →
    v.deg+(p-1+u.deg)+r=n → (M.hom (F.obj x) (F.obj z)).X n)
    (fun a h => auditAlongFinal F (auditPrismRelative F f) v a (n:=n) (by rw [deg_nil] at h; omega))
    (fun _ _ _ _ _ => 0) u a

def auditPrismRearRelativeSlot (f : TermsAt (glue F) r) (n : ℤ) (A : AuditLiteralSlot L x z) :
    (M.hom (F.obj x) (F.obj z)).X n :=
  if H : A.pre.deg+(A.gr-1+A.tail.deg)+r=n then
    auditPrismRelativeRearFace F f A.pre A.arrow A.tail H
  else 0

private theorem audit_along_following_merge_rear (f : TermsAt (glue F) r)
    (v : Walk L y z) (a : (L.hom d y).X p) (u : Walk L x d) (h : v.deg+(p-1+u.deg)+r=n) :
    auditAlongFollowing F (auditPrismRelative F f) v a u (n:=n) (by omega) =
      auditPrismRelativeMergeFace F f v a u h + auditPrismRelativeRearFace F f v a u h := by
  cases u with
  | nil => exact (zero_add _).symm
  | cons b u => exact (add_zero _).symm

theorem audit_prism_along_scan_trace (f : TermsAt (glue F) r)
    (v : Walk L y z) (u : Walk L x y) (h : v.deg+u.deg+r=n) :
    auditAlongScan F (auditPrismRelative F f) v u (n:=n) (by omega) =
      ((audit_literal_slot_trace v u).map (auditPrismUnaryRelativeSlot F f n)).sum +
        ((audit_literal_slot_trace v u).map (auditPrismMergeRelativeSlot F f n)).sum +
        ((audit_literal_slot_trace v u).map (auditPrismRearRelativeSlot F f n)).sum := by
  induction u with
  | nil =>
    change (0 : (M.hom (F.obj x) (F.obj z)).X n)=0+0+0
    simp
  | @cons i j p a u ih =>
    let V := v.append (.cons a (.nil i))
    let A : AuditLiteralSlot L x z := ⟨i,j,p,v,a,u⟩
    have hA : v.deg+(p-1+u.deg)+r=n := h
    have hv : V.deg+u.deg+r=n := by dsimp only [V]; rw [deg_append,deg_cons,deg_nil]; omega
    have d₀ : auditPrismUnaryRelativeSlot F f n A =
        auditAlongInside F (auditPrismRelative F f) v a u (n:=n) (by omega) := by
      unfold auditPrismUnaryRelativeSlot
      rw [dif_pos hA]
      rfl
    have d₁ : auditPrismMergeRelativeSlot F f n A = auditPrismRelativeMergeFace F f v a u hA := by
      unfold auditPrismMergeRelativeSlot
      rw [dif_pos hA]
    have d₂ : auditPrismRearRelativeSlot F f n A = auditPrismRelativeRearFace F f v a u hA := by
      unfold auditPrismRearRelativeSlot
      rw [dif_pos hA]
    change auditAlongInside F (auditPrismRelative F f) v a u (n:=n) _ +
        auditAlongFollowing F (auditPrismRelative F f) v a u (n:=n) _ +
        auditAlongScan F (auditPrismRelative F f) V u (n:=n) _ =
      (auditPrismUnaryRelativeSlot F f n A + ((audit_literal_slot_trace V u).map (auditPrismUnaryRelativeSlot F f n)).sum) +
      (auditPrismMergeRelativeSlot F f n A + ((audit_literal_slot_trace V u).map (auditPrismMergeRelativeSlot F f n)).sum) +
      (auditPrismRearRelativeSlot F f n A + ((audit_literal_slot_trace V u).map (auditPrismRearRelativeSlot F f n)).sum)
    rw [audit_along_following_merge_rear F f v a u hA,ih V hv,d₀,d₁,d₂]
    abel

private theorem auditPrismRearRelativeAppendedSlotZero (f : TermsAt (glue F) r)
    (A : AuditLiteralSlot L d z) (a : (L.hom x d).X p) :
    auditPrismRearRelativeSlot F f n (A.after (.cons a (.nil x)))=0 := by
  rcases A with ⟨d,y,q,v,b,w⟩
  cases w <;> unfold auditPrismRearRelativeSlot <;> split <;> rfl

private theorem auditPrismRearMapZero {X G : Type*} [AddMonoid G] (xs : List X)
    (g : X → G) (h : ∀ x, g x=0) : (xs.map g).sum=0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.map_cons,List.sum_cons,h a,ih,zero_add]

theorem audit_prism_relative_rear_snoc (f : TermsAt (glue F) r)
    (v : Walk L y z) (u : Walk L d y) (a : (L.hom x d).X p)
    (h : v.deg+(u.append (.cons a (.nil x))).deg+r=n) :
    ((audit_literal_slot_trace v (u.append (.cons a (.nil x)))).map (auditPrismRearRelativeSlot F f n)).sum =
      auditAlongFinal F (auditPrismRelative F f) (v.append u) a (n:=n)
        (by rw [deg_append]; rw [deg_append,deg_cons,deg_nil] at h; omega) := by
  rw [audit_literal_slot_trace_append,List.map_append,List.sum_append,List.map_map]
  change ((audit_literal_slot_trace v u).map
    (fun A => auditPrismRearRelativeSlot F f n (A.after (.cons a (.nil x))))).sum + _ = _
  rw [auditPrismRearMapZero _ _ (fun A => auditPrismRearRelativeAppendedSlotZero F f (n:=n) A a),zero_add]
  change auditPrismRearRelativeSlot F f n (⟨x,d,p,v.append u,a,.nil x⟩ : AuditLiteralSlot L x z)+0=_
  rw [add_zero]
  have h' : (v.append u).deg+(p-1+(Walk.nil (L:=L) x).deg)+r=n := by
    rw [deg_append,deg_nil]
    rw [deg_append,deg_cons,deg_nil] at h
    omega
  unfold auditPrismRearRelativeSlot
  rw [dif_pos h']
  rfl

#print axioms audit_prism_along_scan_trace
#print axioms audit_prism_relative_rear_snoc
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
