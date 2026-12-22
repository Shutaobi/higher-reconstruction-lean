import HigherReconstruction.DiagonalBRTVAdmitShift

/-!
For a graded cohomology map with actual composition and unit laws,
H⁰ full faithfulness implies every Hⁿ Hom isomorphism provided the
source has actual shifts. The target Hom universe is independent;
the necessary shifts in the target are obtained from the given map.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
universe u v w a b
variable {k : Type u} [Field k] {O : Type w} {P : Type b}
variable {L : Table.{u,v,w} k O} {M : Table.{u,a,b} k P}

def postShiftEquiv31 {Y Y' : O} (X : O) (n : ℤ)
    (u : L.Hom Y' Y n) (v : L.Hom Y Y' (-n))
    (hvu : L.comp (neg_add_cancel n) v u = L.ident Y')
    (huv : L.comp (add_neg_cancel n) u v = L.ident Y) :
    L.Hom X Y n ≃ L.Hom X Y' 0 where
  toFun x := L.comp (neg_add_cancel n) v x
  invFun y := L.comp (add_zero n) u y
  left_inv x := by
    change L.comp (add_zero n) u (L.comp (neg_add_cancel n) v x) = x
    rw [← L.reassocH (add_neg_cancel n) (zero_add n) (neg_add_cancel n) (add_zero n),
      huv,(unitH x).1]
  right_inv y := by
    change L.comp (neg_add_cancel n) v (L.comp (add_zero n) u y) = y
    rw [← L.reassocH (neg_add_cancel n) (zero_add (0:ℤ)) (add_zero n) (neg_add_cancel n),
      hvu,(unitH y).1]

theorem degreewise_bijective_of_HZero_shifts31 (F : O → P)
    (G : ∀ X Y n, L.Hom X Y n → M.Hom (F X) (F Y) n)
    (hid : ∀ X, G X X 0 (L.ident X) = M.ident (F X))
    (hmul : ∀ {X Y Z : O} {p q r : ℤ} (e : p+q=r)
      (v : L.Hom Y Z p) (u : L.Hom X Y q),
      G X Z r (L.comp e v u) = M.comp e (G Y Z p v) (G X Y q u))
    (hsh : L.Shifts)
    (h0 : ∀ X Y, Function.Bijective (G X Y 0))
    (X Y : O) (n : ℤ) : Function.Bijective (G X Y n) := by
  obtain ⟨W,u,v,hvu,huv⟩ := hsh Y n
  have huv' : M.comp (add_neg_cancel n) (G W Y n u) (G Y W (-n) v) = M.ident (F Y) := by
    rw [← hmul,huv,hid]
  have hvu' : M.comp (neg_add_cancel n) (G Y W (-n) v) (G W Y n u) = M.ident (F W) := by
    rw [← hmul,hvu,hid]
  let eL := postShiftEquiv31 X n u v hvu huv
  let eM := postShiftEquiv31 (F X) n (G W Y n u) (G Y W (-n) v) hvu' huv'
  have hread (z : L.Hom X Y n) : G X W 0 (eL z) = eM (G X Y n z) :=
    hmul (neg_add_cancel n) v z
  constructor
  · intro x y hxy
    apply eL.injective
    exact (h0 X W).1 ((hread x).trans ((congrArg eM hxy).trans (hread y).symm))
  · intro y
    obtain ⟨z,hz⟩ := (h0 X W).2 (eM y)
    refine ⟨eL.symm z,eM.injective ?_⟩
    rw [← hread,Equiv.apply_symm_apply,hz]

#print axioms postShiftEquiv31
#print axioms degreewise_bijective_of_HZero_shifts31
end HigherReconstruction.PointRecovery.Morita.Table
end
