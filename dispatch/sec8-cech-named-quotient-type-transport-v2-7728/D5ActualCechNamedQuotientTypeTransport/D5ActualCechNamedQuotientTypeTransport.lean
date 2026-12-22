import HigherReconstruction.D5GeoCechPositive

/-! Transport the actual quotient addition and additive equivalence
along equal carrier types. Each equality uses one explicit universe.
No local instance synthesis is required across the equality. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u v

def actualTypeTransportAdd {A A' : Type u} (h : A = A') (a : Add A') : Add A :=
  h.symm ▸ a

def actualTypeTransportAddEquiv {A A' : Type u} {B B' : Type v}
    (h : A = A') (k : B = B') (a : Add A') (b : Add B') (e : @AddEquiv A' B' a b) :
    @AddEquiv A B (actualTypeTransportAdd h a) (actualTypeTransportAdd k b) := by
  cases h
  cases k
  exact e

theorem actualTypeTransportAddEquiv_atCast {A A' : Type u} {B B' : Type v}
    (h : A = A') (k : B = B') (a : Add A') (b : Add B')
    (e : @AddEquiv A' B' a b) (x : A') :
    (@AddEquiv.toEquiv A B (actualTypeTransportAdd h a) (actualTypeTransportAdd k b)
        (actualTypeTransportAddEquiv h k a b e)) (cast h.symm x) =
      cast k.symm ((@AddEquiv.toEquiv A' B' a b e) x) := by
  cases h
  cases k
  rfl

theorem actualTypeTransportCast_back {A A' : Type u} (h : A = A') (x : A') :
    cast h (cast h.symm x) = x := by
  cases h
  rfl

#print axioms actualTypeTransportAdd
#print axioms actualTypeTransportAddEquiv
#print axioms actualTypeTransportAddEquiv_atCast
#print axioms actualTypeTransportCast_back
end HigherReconstruction.D5Contact.Formal.Geometry.Cech
