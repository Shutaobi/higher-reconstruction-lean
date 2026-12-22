import HigherReconstruction.DiagonalBRTVDrinfeldWordJetRawHead31

/-! Actual graded source action on every raw length: bilinearity, unit,
and strict composition use only the original source table. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
open scoped DirectSum TensorProduct Classical
universe u
variable {k : Type u} [Field k] {X : Type (u+1)}
variable {L : Table.{u,u+1,u+1} k X} {Acy : X → Prop}

theorem jetRawTableAssocAt31 (T : Table.{u,u+1,u+1} k X)
    {A B C D : X} {p q r n m s : ℤ}
    (e : p+q=n) (h : n+r=m) (j : q+r=s) (d : p+s=m)
    (x : (T.hom C D).X p) (y : (T.hom B C).X q) (z : (T.hom A B).X r) :
    T.m h (T.m e x y) z = T.m d x (T.m j y z) := by
  subst s
  exact T.assoc e h x y z

theorem jetRawHeadBlock_add31 {B C : X} {p q m : ℤ} (e : p+q=m)
    (A : X) (f g : (L.hom B C).X p) (n : ℕ) :
    jetRawHeadBlock31 (Acy:=Acy) e A (f+g) n =
      jetRawHeadBlock31 e A f n + jetRawHeadBlock31 e A g n := by
  cases n with
  | zero => exact map_add (L.m e) f g
  | succ n =>
    apply DirectSum.linearMap_ext (R:=k) (M:=literalRawBlockCell31 L Acy n A B q)
    intro i
    apply TensorProduct.ext'
    intro x y
    change jetRawHeadBlock31 e A (f+g) (n+1) (literalRawBlockPureIn31 n A B q i x y) =
      jetRawHeadBlock31 e A f (n+1) (literalRawBlockPureIn31 n A B q i x y) +
        jetRawHeadBlock31 e A g (n+1) (literalRawBlockPureIn31 n A B q i x y)
    rw [jetRawHeadBlock_pure31 e n A i (f+g),jetRawHeadBlock_pure31 e n A i f,
      jetRawHeadBlock_pure31 e n A i g]
    let R := jetRawPureHead31 n A C m i y
    let G := L.m (a:=i.1.val) (b:=B) (c:=C) (show p+(q+1-i.2)=m+1-i.2 by omega)
    change R (G (f+g) x) = R (G f x) + R (G g x)
    rw [map_add G f g,LinearMap.add_apply,map_add]

theorem jetRawHeadBlock_smul31 {B C : X} {p q m : ℤ} (e : p+q=m)
    (A : X) (a : k) (f : (L.hom B C).X p) (n : ℕ) :
    jetRawHeadBlock31 (Acy:=Acy) e A (a • f) n = a • jetRawHeadBlock31 e A f n := by
  cases n with
  | zero => exact map_smul (L.m e) a f
  | succ n =>
    apply DirectSum.linearMap_ext (R:=k) (M:=literalRawBlockCell31 L Acy n A B q)
    intro i
    apply TensorProduct.ext'
    intro x y
    change jetRawHeadBlock31 e A (a • f) (n+1) (literalRawBlockPureIn31 n A B q i x y) =
      a • jetRawHeadBlock31 e A f (n+1) (literalRawBlockPureIn31 n A B q i x y)
    rw [jetRawHeadBlock_pure31 e n A i (a • f),jetRawHeadBlock_pure31 e n A i f]
    let R := jetRawPureHead31 n A C m i y
    let G := L.m (a:=i.1.val) (b:=B) (c:=C) (show p+(q+1-i.2)=m+1-i.2 by omega)
    change R (G (a • f) x) = a • R (G f x)
    rw [map_smul G a f,LinearMap.smul_apply,map_smul]

theorem jetRawHeadBlock_unit31 (A B : X) (q : ℤ) (n : ℕ) :
    jetRawHeadBlock31 (Acy:=Acy) (zero_add q) A (L.id B) n = LinearMap.id := by
  cases n with
  | zero =>
    apply LinearMap.ext
    intro x
    exact (L.unit x).1
  | succ n =>
    apply DirectSum.linearMap_ext (R:=k) (M:=literalRawBlockCell31 L Acy n A B q)
    intro i
    apply TensorProduct.ext'
    intro x y
    change jetRawHeadBlock31 (zero_add q) A (L.id B) (n+1) (literalRawBlockPureIn31 n A B q i x y) =
      literalRawBlockPureIn31 n A B q i x y
    rw [jetRawHeadBlock_pure31]
    exact congrArg (fun head => literalRawBlockPureIn31 n A B q i head y) (L.unit x).1

theorem jetRawHeadBlock_comp31 {B C D : X} {p q r n m s : ℤ}
    (e : p+q=n) (h : n+r=m) (j : q+r=s) (d : p+s=m)
    (A : X) (f : (L.hom C D).X p) (g : (L.hom B C).X q) (l : ℕ) :
    (jetRawHeadBlock31 (Acy:=Acy) d A f l).comp (jetRawHeadBlock31 j A g l) =
      jetRawHeadBlock31 h A (L.m e f g) l := by
  cases l with
  | zero =>
    apply LinearMap.ext
    intro x
    exact (jetRawTableAssocAt31 L e h j d f g x).symm
  | succ l =>
    apply DirectSum.linearMap_ext (R:=k) (M:=literalRawBlockCell31 L Acy l A B r)
    intro i
    apply TensorProduct.ext'
    intro x y
    change jetRawHeadBlock31 d A f (l+1)
        (jetRawHeadBlock31 j A g (l+1) (literalRawBlockPureIn31 l A B r i x y)) =
      jetRawHeadBlock31 h A (L.m e f g) (l+1) (literalRawBlockPureIn31 l A B r i x y)
    rw [jetRawHeadBlock_pure31,jetRawHeadBlock_pure31,jetRawHeadBlock_pure31]
    refine congrArg (fun head => literalRawBlockPureIn31 l A D m i head y) ?_
    exact (jetRawTableAssocAt31 L e (show n+(r+1-i.2)=m+1-i.2 by omega)
      (show q+(r+1-i.2)=s+1-i.2 by omega)
      (show p+(s+1-i.2)=m+1-i.2 by omega) f g x).symm

#print axioms jetRawTableAssocAt31
#print axioms jetRawHeadBlock_add31
#print axioms jetRawHeadBlock_smul31
#print axioms jetRawHeadBlock_unit31
#print axioms jetRawHeadBlock_comp31
end HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
end
