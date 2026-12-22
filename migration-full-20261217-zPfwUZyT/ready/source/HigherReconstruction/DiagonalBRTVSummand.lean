import HigherReconstruction.DiagonalBRTVGraded
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
namespace Table
universe a b c
variable {T : Type a} {J : Type b} {K : Type c}
    {L : Table.{u,v,w} k S} {M : Table.{u,v,a} k T}
    {U V W Z : S} {q t l : ℤ}


namespace Karoubi

def closed (L : Table.{u,v,w} k S) : Prop := ∀ (x : S) (e : L.Hom x x 0),
  L.comp (zero_add 0) e e = e → ∃ (y : S) (i : L.Hom y x 0) (p : L.Hom x y 0),
    L.comp (zero_add 0) p i = L.ident y ∧ L.comp (zero_add 0) i p = e

local infixr:78 " ⊚ " => L.comp (zero_add 0)

theorem assoc (a : L.Hom W Z 0) (b : L.Hom V W 0) (c : L.Hom U V 0) :
    (a ⊚ b) ⊚ c = a ⊚ (b ⊚ c) :=
  L.reassocH (zero_add 0) (zero_add 0) (zero_add 0) (zero_add 0) _ _ _

theorem idem (i : L.Hom U W 0) (p : L.Hom W U 0) (h : p ⊚ i = L.ident U) :
    (i ⊚ p) ⊚ (i ⊚ p) = i ⊚ p := by
  rw [assoc,← assoc p,h,(unitH p).1]

theorem same (i : L.Hom U W 0) (p : L.Hom W U 0)
    (j : L.Hom V W 0) (q : L.Hom W V 0)
    (h : p ⊚ i = L.ident U) (_g : q ⊚ j = L.ident V) (e : i ⊚ p = j ⊚ q) :
    (p ⊚ j) ⊚ (q ⊚ i) = L.ident U := by
  rw [assoc,← assoc j,← e,assoc i,h,(unitH i).2,h]

theorem unique (i : L.Hom U W 0) (p : L.Hom W U 0)
    (j : L.Hom V W 0) (q : L.Hom W V 0)
    (h : p ⊚ i = L.ident U) (g : q ⊚ j = L.ident V) (e : i ⊚ p = j ⊚ q) :
    Nonempty (L.Match U V) :=
  ⟨⟨pick _ _ (q ⊚ i),pick _ _ (p ⊚ j),by
      rw [degreeZero,degreeZero,cls_pick,cls_pick]
      exact same i p j q h g e,by
      rw [degreeZero,degreeZero,cls_pick,cls_pick]
      exact same j q i p g h e.symm⟩⟩

#print axioms idem
#print axioms unique

end Karoubi
end Table
end HigherReconstruction.PointRecovery.Morita
end
