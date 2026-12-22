import HigherReconstruction.HRMarkedGraphPrismOneRead

/-!
# The actual first differential equation for the seam prism

At a closed homogeneous source arrow the prism has exactly the two
computed words. Applying the real output differential and the
original graph cycle equation gives the two exterior terms with
the signed middle faces cancelled. This is the arity-one equation
only; it does not claim the arbitrary-word comparison.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights DiagonalRight Table.Walk
universe u v w s
variable {k : Type u} [Field k] {S : Type w} {T : Type s}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T} (F : L.Embedding M)
  {x y : S} {p r n : ℤ}
set_option maxHeartbeats 2750000
set_option maxRecDepth 6900

private theorem prismTwistSub {D : Type*} [AddCommGroup D] (p : ℤ) (a b : D) :
    twist p (a-b)=twist p a-twist p b := by
  unfold twist
  split <;> simp [sub_eq_add_neg,add_comm]

private theorem prismTwistTwice {D : Type*} [AddCommGroup D] (p : ℤ) (a : D) :
    twist p (twist p a)=a := by
  unfold twist
  split <;> simp_all

private theorem prismNegTwistBefore {D : Type*} [AddCommGroup D] (p : ℤ) (a : D) :
    -twist (p-1) a = twist p a := by
  calc
    -twist (p-1) a = twist 1 (twist (p-1) a) := by simp [twist]
    _ = twist p a := by rw [← twist_sum,show (1:ℤ)+(p-1)=p by omega]

theorem audit_seam_prism_one_letter_d (c : Walk.Cycle (glue F) r) (a : (L.hom x y).X p)
    (ha : (L.hom x y).d p a=0) (h : (p-1)+(r-1)=n) :
    (M.hom (F.obj x) (F.obj y)).d n (auditSeamPrism F c.terms (.cons a (.nil x)) n) =
      twist p (auditSeamOuterLeft F c.terms a (n:=n+1) (by omega)) -
        auditSeamOuterRight F c.terms a (n:=n+1) (by omega) := by
  have hA : (auditSeamWordLeft F a).deg+r=n := by change p-1+(0-1+0)+r=n; omega
  have hB : (auditSeamWordRight F a).deg+r=n := by change 0-1+(p-1+0)+r=n; omega
  have HA := c.cycle (auditSeamWordLeft F a) hA
  have HB := c.cycle (auditSeamWordRight F a) hB
  have eq := congrArg (fun z : (M.hom (F.obj x) (F.obj y)).X (n+1) => twist p z)
    (audit_actual_seam_closed_two_word_boundary F c a ha (n:=n+1) (by omega))
  rw [prismTwistSub,prismTwistSub,prismTwistTwice,prismTwistTwice] at eq
  change ((glue F).hom (.inr (F.obj x)) (.inl y)).d n
      (auditSeamPrism F c.terms (.cons a (.nil x)) n) = _
  rw [audit_seam_prism_one_letter_read F c.terms a h,map_add,map_neg,map_neg,
    twist_map,prismNegTwistBefore,HA,HB]
  rwa [sub_eq_add_neg,add_comm] at eq

#print axioms audit_seam_prism_one_letter_d
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
