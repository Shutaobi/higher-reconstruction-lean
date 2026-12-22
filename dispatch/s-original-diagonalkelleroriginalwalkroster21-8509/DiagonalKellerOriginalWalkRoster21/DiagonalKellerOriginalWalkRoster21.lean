import HigherReconstruction.DiagonalWalk
import HigherReconstruction.DiagonalGraphTable

/-! Endpoint-and-degree census of the original native Walk. This
records source, target, and unsuspended degree in the walk's own
composition order. It does not replace the walk or forget its actual
letters in any cochain evaluation. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}

namespace Walk
variable {x y z y₀ : S} {p : ℤ}

def originalWalkRoster21 (u : Walk L x y) : List (S × S × ℤ) :=
  Walk.rec (motive:=fun _ _ => List (S × S × ℤ)) []
    (fun {a b d} _ _ ws => (a,b,d) :: ws) u

theorem originalWalkRoster_cons21 (a : (L.hom y z).X p) (u : Walk L x y) :
    originalWalkRoster21 (cons a u) = (y,z,p) :: originalWalkRoster21 u :=
  rfl

theorem originalWalkRoster_append21 (v : Walk L y z) (u : Walk L x y) :
    originalWalkRoster21 (v.append u) = originalWalkRoster21 v ++ originalWalkRoster21 u := by
  induction v with
  | nil => rfl
  | cons a v ih => simp only [append_cons,originalWalkRoster_cons21,List.cons_append,ih]

theorem originalWalkRoster_map21 (F : L.Embedding M) (u : Walk L x y) :
    originalWalkRoster21 (u.map F) =
      (originalWalkRoster21 u).map (fun j => (F.obj j.1,F.obj j.2.1,j.2.2)) := by
  induction u with
  | nil => rfl
  | cons a u ih => simp only [map_cons,originalWalkRoster_cons21,List.map_cons,ih]

theorem originalWalkRoster_suspendedDegree21 (u : Walk L x y) :
    u.deg = Terms.wt ((originalWalkRoster21 u).map (fun j => j.2.2)) := by
  induction u with
  | nil => rfl
  | cons a u ih => simp only [deg_cons,originalWalkRoster_cons21,List.map_cons,Terms.wt,ih]

/-- Changing a single original arrow with the same endpoints and
degree leaves the entire ordered roster of the longer walk intact. -/
theorem originalWalkRoster_replaceSlot21 (v : Walk L y z) (u : Walk L x y₀)
    (a b : (L.hom y₀ y).X p) :
    originalWalkRoster21 (v.append (cons a u)) = originalWalkRoster21 (v.append (cons b u)) := by
  simp only [originalWalkRoster_append21,originalWalkRoster_cons21]

#print axioms originalWalkRoster_append21
#print axioms originalWalkRoster_map21
#print axioms originalWalkRoster_suspendedDegree21
#print axioms originalWalkRoster_replaceSlot21
end Walk

namespace Graph
open Table.Walk
variable (F : L.Embedding M)

/-- With any lengths on the two pure sides, the ordered roster has
the two actual embedded rosters and the single indicated P_F letter. -/
theorem literalOneMixedGraphRoster21 {a a₁ : S} {b₀ b : T} {p : ℤ}
    (v : Walk L a a₁) (z : (M.hom b (F.obj a)).X p) (u : Walk M b₀ b) :
    originalWalkRoster21 ((v.map (left F)).append
      (Walk.cons (L:=glue F) (x:=Sum.inr b₀) (y:=Sum.inr b) (z:=Sum.inl a) (p:=p)
        z (u.map (right F)))) =
      (originalWalkRoster21 v).map (fun j => (Sum.inl j.1,Sum.inl j.2.1,j.2.2)) ++
        ((Sum.inr b,Sum.inl a,p) ::
          (originalWalkRoster21 u).map (fun j => (Sum.inr j.1,Sum.inr j.2.1,j.2.2))) := by
  simp only [originalWalkRoster_append21,originalWalkRoster_cons21,originalWalkRoster_map21,
    left,right]

#print axioms literalOneMixedGraphRoster21
end Graph
end HigherReconstruction.PointRecovery.Morita.Table
end
