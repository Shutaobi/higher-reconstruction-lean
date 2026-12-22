import HigherReconstruction.HRMarkedGeneralCupTraceValues

/-!
# Exact indices of the original cut and marked-slot traces

Indices count the actual arrows, not a substitute word. The i-th cut
is the i-th split of the suffix, and the i-th marked event retains
the actual homogeneous letter at that slot. In both cases the given
prefix and suffix concatenate to the original input.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {x y z : S}
set_option maxHeartbeats 2300000
set_option maxRecDepth 6500

def auditWalkLength (w : Walk L x y) : ℕ :=
  Walk.rec (motive:=fun _ _ => ℕ) 0 (fun _ _ n => n+1) w

theorem audit_walk_length_append (v : Walk L y z) (w : Walk L x y) :
    auditWalkLength (v.append w) = auditWalkLength v + auditWalkLength w := by
  induction v with
  | nil => exact (zero_add _).symm
  | cons a v ih =>
    change auditWalkLength (v.append w)+1 = auditWalkLength v+1+auditWalkLength w
    rw [ih]
    omega

theorem audit_literal_cut_trace_length (v : Walk L y z) (w : Walk L x y) :
    (audit_literal_cut_trace v w).length = auditWalkLength w+1 := by
  induction w with
  | nil => rfl
  | @cons i j p a w ih =>
    change (audit_literal_cut_trace (v.append (.cons a (.nil i))) w).length+1 =
      (auditWalkLength w+1)+1
    rw [ih]

theorem audit_literal_slot_trace_length (v : Walk L y z) (w : Walk L x y) :
    (audit_literal_slot_trace v w).length = auditWalkLength w := by
  induction w with
  | nil => rfl
  | @cons i j p a w ih =>
    change (audit_literal_slot_trace (v.append (.cons a (.nil i))) w).length+1 =
      auditWalkLength w+1
    rw [ih]

theorem audit_literal_cut_trace_at (v : Walk L y z) (w : Walk L x y)
    (j : ℕ) (hj : j < (audit_literal_cut_trace v w).length) :
    let C := (audit_literal_cut_trace v w)[j]'hj
    auditWalkLength C.pre = auditWalkLength v+j ∧
      auditWalkLength C.tail+j = auditWalkLength w ∧ C.pre.append C.tail = v.append w := by
  induction w generalizing j with
  | nil =>
    change j<1 at hj
    have ej : j=0 := by omega
    subst j
    change auditWalkLength v = auditWalkLength v+0 ∧ 0+0=0 ∧
      v.append (.nil x) = v.append (.nil x)
    simp
  | @cons i y' p a w ih =>
    cases j with
    | zero =>
      change auditWalkLength v=auditWalkLength v+0 ∧
        auditWalkLength (.cons a w)+0=auditWalkLength (.cons a w) ∧
          v.append (.cons a w)=v.append (.cons a w)
      simp
    | succ j =>
      let U : Walk L i y' := .cons a (.nil i)
      let V := v.append U
      have h' : j < (audit_literal_cut_trace V w).length := Nat.lt_of_succ_lt_succ hj
      let C := (audit_literal_cut_trace V w)[j]'h'
      have H := ih V j h'
      change auditWalkLength C.pre = auditWalkLength v+(j+1) ∧
        auditWalkLength C.tail+(j+1)=auditWalkLength (.cons a w) ∧
          C.pre.append C.tail = v.append (.cons a w)
      have hV : auditWalkLength V = auditWalkLength v+1 := audit_walk_length_append v U
      have hn : auditWalkLength (.cons a w) = auditWalkLength w+1 := rfl
      refine ⟨?_,?_,H.2.2.trans (audit_cup_slot_append_assoc v U w)⟩
      · have h₀ : auditWalkLength C.pre = auditWalkLength V+j := H.1
        omega
      · have h₀ : auditWalkLength C.tail+j = auditWalkLength w := H.2.1
        omega

theorem audit_literal_slot_trace_at (v : Walk L y z) (w : Walk L x y)
    (j : ℕ) (hj : j < (audit_literal_slot_trace v w).length) :
    let C := (audit_literal_slot_trace v w)[j]'hj
    auditWalkLength C.pre = auditWalkLength v+j ∧
      auditWalkLength C.tail+(j+1) = auditWalkLength w ∧
        C.pre.append (.cons C.arrow C.tail) = v.append w := by
  induction w generalizing j with
  | nil => exact (Nat.not_lt_zero _ hj).elim
  | @cons i y' p a w ih =>
    cases j with
    | zero =>
      change auditWalkLength v=auditWalkLength v+0 ∧
        auditWalkLength w+(0+1)=auditWalkLength (.cons a w) ∧
          v.append (.cons a w)=v.append (.cons a w)
      exact ⟨(Nat.add_zero _).symm,rfl,rfl⟩
    | succ j =>
      let U : Walk L i y' := .cons a (.nil i)
      let V := v.append U
      have h' : j < (audit_literal_slot_trace V w).length := Nat.lt_of_succ_lt_succ hj
      let C := (audit_literal_slot_trace V w)[j]'h'
      have H := ih V j h'
      change auditWalkLength C.pre = auditWalkLength v+(j+1) ∧
        auditWalkLength C.tail+(j+1+1)=auditWalkLength (.cons a w) ∧
          C.pre.append (.cons C.arrow C.tail) = v.append (.cons a w)
      have hV : auditWalkLength V = auditWalkLength v+1 := audit_walk_length_append v U
      have hn : auditWalkLength (.cons a w) = auditWalkLength w+1 := rfl
      refine ⟨?_,?_,H.2.2.trans (audit_cup_slot_append_assoc v U w)⟩
      · have h₀ : auditWalkLength C.pre = auditWalkLength V+j := H.1
        omega
      · have h₀ : auditWalkLength C.tail+(j+1)=auditWalkLength w := H.2.1
        omega

#print axioms audit_walk_length_append
#print axioms audit_literal_cut_trace_length
#print axioms audit_literal_slot_trace_length
#print axioms audit_literal_cut_trace_at
#print axioms audit_literal_slot_trace_at
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
