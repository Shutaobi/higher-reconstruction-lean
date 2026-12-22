import HigherReconstruction.DiagonalWalkNativeStructureCochain31
import HigherReconstruction.DiagonalWalkRecursion

/-! The actual suspended structure cochain is multilinear at every
slot. This includes the noncontributing arities, not only pure words. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 145000

theorem nativeStructure31_multilinear (L : Table.{u,v,w} k S) :
    Multilinear (nativeStructure31 L) := by
  intro x y z d p n v u h
  cases v with
  | nil =>
      cases u with
      | nil =>
          have e : p+1=n := by rw [deg_nil,deg_nil] at h; omega
          let F := (rawDiffTransportLM31 (L.hom x y) e).comp (-((L.hom x y).d p))
          refine ⟨F,fun a => ?_⟩
          have g : (cons a (.nil x)).deg+(1+1)=n := by rw [deg_cons,deg_nil]; omega
          change nativeStructure31 L (.cons a (.nil x)) g = _
          exact nativeStructure31_one a g e
      | cons b u =>
          rename_i q
          cases u with
          | nil =>
              have e : p+q=n := by rw [deg_nil,deg_cons,deg_nil] at h; omega
              let F := (rawDiffTransportLM31 (L.hom x y) e).comp
                ((rawTwistLM31 (k:=k) _ (p-1)).comp ((L.m (rfl : p+q=p+q)).flip b))
              refine ⟨F,fun a => ?_⟩
              have g : (cons a (.cons b (.nil x))).deg+(1+1)=n := by rw [deg_cons,deg_cons,deg_nil]; omega
              change nativeStructure31 L (.cons a (.cons b (.nil x))) g = _
              exact (nativeStructure31_two a b g e).trans (congrArg (rawDiffTransportLM31 (L.hom x y) e)
                (rawTwistLM31_apply (k:=k) _ (p-1) (L.m rfl a b)).symm)
          | cons c u =>
              refine ⟨0,fun a => ?_⟩
              change nativeStructure31 L (.cons a (.cons b (.cons c u)))
                (by rw [deg_cons]; rw [deg_nil] at h; omega) = 0
              exact nativeStructure31_higher a b c u _
  | cons b v =>
      rename_i q
      cases v with
      | nil =>
          cases u with
          | nil =>
              have e : q+p=n := by rw [deg_cons,deg_nil,deg_nil] at h; omega
              let F := (rawDiffTransportLM31 (L.hom x z) e).comp
                ((rawTwistLM31 (k:=k) _ (q-1)).comp (L.m (rfl : q+p=q+p) b))
              refine ⟨F,fun a => ?_⟩
              have g : (cons b (.cons a (.nil x))).deg+(1+1)=n := by rw [deg_cons,deg_cons,deg_nil]; omega
              change nativeStructure31 L (.cons b (.cons a (.nil x))) g = _
              exact (nativeStructure31_two b a g e).trans (congrArg (rawDiffTransportLM31 (L.hom x z) e)
                (rawTwistLM31_apply (k:=k) _ (q-1) (L.m rfl b a)).symm)
          | cons c u =>
              refine ⟨0,fun a => ?_⟩
              have g : (cons b (.cons a (.cons c u))).deg+(1+1)=n := by
                rw [deg_cons,deg_cons]
                rw [deg_cons,deg_nil] at h
                omega
              change nativeStructure31 L (.cons b (.cons a (.cons c u))) g = 0
              exact nativeStructure31_higher b a c u g
      | cons c v =>
          cases v with
          | nil =>
              refine ⟨0,fun a => ?_⟩
              have g : (cons b (.cons c (.cons a u))).deg+(1+1)=n := by
                rw [deg_cons,deg_cons,deg_cons]
                rw [deg_cons,deg_cons,deg_nil] at h
                omega
              change nativeStructure31 L (.cons b (.cons c (.cons a u))) g = 0
              exact nativeStructure31_higher b c a u g
          | cons e v =>
              refine ⟨0,fun a => ?_⟩
              have g : (cons b (.cons c (.cons e (v.append (.cons a u))))).deg+(1+1)=n := by
                rw [deg_cons,deg_cons,deg_cons,deg_append,deg_cons]
                rw [deg_cons,deg_cons,deg_cons] at h
                omega
              change nativeStructure31 L (.cons b (.cons c (.cons e (v.append (.cons a u))))) g = 0
              exact nativeStructure31_higher b c e _ g

#print axioms nativeStructure31_multilinear
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
