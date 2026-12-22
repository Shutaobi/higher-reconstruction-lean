import HigherReconstruction.DiagonalBRTVStrictConeFunctorHGradedOps31

/-! Pull back a concrete Match only through the actual Hom quasi
maps. Both inverse classes are lifted, and their genuine two
equations are reflected by injectivity on those same end H⁰. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open DiagonalTower
open DiagonalClasses (onH onH_bij pick cls_pick)
universe u v a b
variable {k : Type u} [Field k] {S : Type a} {T : Type b}
variable {L : Table.{u,v,a} k S} {M : Table.{u,v,b} k T} {F : S → T}

theorem strictMatch_pullback31 (f : Table.StrictConeFunctor31 L M F)
    (h : ∀ A B, Quasi (f.map A B)) {A B : S} (m : M.Match (F A) (F B)) :
    Nonempty (L.Match A B) := by
  obtain ⟨x,hx⟩ := (onH_bij (f.map A B) (h A B) 0).surjective (Table.degreeZero m.f)
  obtain ⟨y,hy⟩ := (onH_bij (f.map B A) (h B A) 0).surjective (Table.degreeZero m.g)
  have hx' : L.comp (zero_add 0) y x = L.ident A := by
    apply (onH_bij (f.map A A) (h A A) 0).injective
    rw [f.onHComp31,hy,hx,f.onHUnit31]
    exact m.gf
  have hy' : L.comp (zero_add 0) x y = L.ident B := by
    apply (onH_bij (f.map B B) (h B B) 0).injective
    rw [f.onHComp31,hx,hy,f.onHUnit31]
    exact m.fg
  exact ⟨⟨pick (L.hom A B) 0 x,pick (L.hom B A) 0 y,
    by simpa only [Table.degreeZero,cls_pick] using hx',
    by simpa only [Table.degreeZero,cls_pick] using hy'⟩⟩

variable {V W : Type a} {P : Table.{u,v,a} k V} {Q : Table.{u,v,a} k W} {G : V → W}

def strictActualQuasiEquiv31 (f : Table.StrictConeFunctor31 P Q G)
    (hq : ∀ A B, Quasi (f.map A B))
    (hd : ∀ B, ∃ A, Nonempty (Q.Match (G A) B)) :
    Morita.QuasiEquivalence (Morita.Category.mk V P) (Morita.Category.mk W Q) where
  toEmbedding :=
    { obj := G
      arrow := { f := f.map, one := f.unit, mul := f.comp, quasi := hq } }
  dense := hd

#print axioms strictMatch_pullback31
#print axioms strictActualQuasiEquiv31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
