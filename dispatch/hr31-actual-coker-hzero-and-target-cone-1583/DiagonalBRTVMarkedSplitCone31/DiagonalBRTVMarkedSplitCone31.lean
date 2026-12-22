import HigherReconstruction.DiagonalBRTVAdmit

/-! A represented cone over a fixed arrow follows from the five
actual strong cone matrix identities. No quasi-isomorphism of a
functor on ambient Hom complexes is required for this certificate. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalRight DiagonalTower DiagonalEnriched DiagonalTriangle ConeTransport
universe u v w
variable {k : Type u} [Field k] {S : Type w}
variable {L : Table.{u,v,w} k S} {X Y Z : S}
set_option maxHeartbeats 750000
set_option maxRecDepth 4300

/-- Strong graded splitting data for the same specified cone test.
The test already records d(i)=0 and d(h)=i∘f. -/
structure SplitConeMatrix31 (c : L.Test X Y Z) where
  p : (L.hom Z Y).X 0
  q : (L.hom Z X).X 1
  pi : L.m (zero_add (0:ℤ)) p c.i.val = L.id Y
  pj : L.m (zero_add (-1:ℤ)) p c.h = 0
  qi : L.m (add_zero (1:ℤ)) q c.i.val = 0
  qj : L.m (show (1:ℤ)+(-1)=0 by decide) q c.h = L.id X
  split : L.m (zero_add (0:ℤ)) c.i.val p +
    L.m (show (-1:ℤ)+1=0 by decide) c.h q = L.id Z

namespace SplitConeMatrix31
variable {c : L.Test X Y Z} (d : SplitConeMatrix31 c)

def read (W : S) (n : ℤ) :
    (L.hom W Z).X n → (mappingCone (post W c.f)).X n :=
  fun u => (L.m (zero_add n) d.p u,L.m (show (1:ℤ)+n=n+1 by omega) d.q u)

theorem read_left (W : S) (n : ℤ) :
    Function.LeftInverse (d.read W n) ((c.check W).app n) := by
  rintro ⟨a,b⟩
  apply Prod.ext
  · change L.m (zero_add n) d.p
        (L.m (zero_add n) c.i.val a + L.m (show (-1:ℤ)+(n+1)=n by omega) c.h b) = a
    have p₁ := (L.reassoc (zero_add (0:ℤ)) (zero_add n) (zero_add n) (zero_add n)
      d.p c.i.val a).symm
    have p₂ := (L.reassoc (zero_add (-1:ℤ)) (show (-1:ℤ)+(n+1)=n by omega)
      (show (-1:ℤ)+(n+1)=n by omega) (zero_add n) d.p c.h b).symm
    rw [map_add,p₁,p₂,d.pi,d.pj,map_zero,LinearMap.zero_apply,add_zero]
    exact (L.unit a).1
  · change L.m (show (1:ℤ)+n=n+1 by omega) d.q
        (L.m (zero_add n) c.i.val a + L.m (show (-1:ℤ)+(n+1)=n by omega) c.h b) = b
    have q₁ := (L.reassoc (add_zero (1:ℤ)) (show (1:ℤ)+n=n+1 by omega)
      (zero_add n) (show (1:ℤ)+n=n+1 by omega) d.q c.i.val a).symm
    have q₂ := (L.reassoc (show (1:ℤ)+(-1)=0 by decide) (zero_add (n+1))
      (show (-1:ℤ)+(n+1)=n by omega) (show (1:ℤ)+n=n+1 by omega) d.q c.h b).symm
    rw [map_add,q₁,q₂,d.qi,d.qj,map_zero,LinearMap.zero_apply,zero_add]
    exact (L.unit b).1

theorem read_right (W : S) (n : ℤ) :
    Function.RightInverse (d.read W n) ((c.check W).app n) := by
  intro u
  change L.m (zero_add n) c.i.val (L.m (zero_add n) d.p u) +
    L.m (show (-1:ℤ)+(n+1)=n by omega) c.h (L.m (show (1:ℤ)+n=n+1 by omega) d.q u) = u
  have h₁ := (L.reassoc (zero_add (0:ℤ)) (zero_add n) (zero_add n) (zero_add n)
    c.i.val d.p u).symm
  have h₂ := (L.reassoc (show (-1:ℤ)+1=0 by decide) (zero_add n)
    (show (1:ℤ)+n=n+1 by omega) (show (-1:ℤ)+(n+1)=n by omega) c.h d.q u).symm
  rw [h₁,h₂]
  have hs : L.m (zero_add n)
      (L.m (zero_add (0:ℤ)) c.i.val d.p + L.m (show (-1:ℤ)+1=0 by decide) c.h d.q) u =
      L.m (zero_add n) (L.m (zero_add (0:ℤ)) c.i.val d.p) u +
        L.m (zero_add n) (L.m (show (-1:ℤ)+1=0 by decide) c.h d.q) u := by
    rw [map_add,LinearMap.add_apply]
  rw [← hs,d.split]
  exact (L.unit u).1

theorem represents (d : SplitConeMatrix31 c) : c.represents := by
  intro W
  exact strictIso _ (fun n => ⟨(d.read_left W n).injective,(d.read_right W n).surjective⟩)

theorem hasCone (d : SplitConeMatrix31 c) : HasCone c.f Z :=
  ⟨c,rfl,d.represents⟩

#print axioms read_left
#print axioms read_right
#print axioms represents
#print axioms hasCone
end SplitConeMatrix31
end HigherReconstruction.PointRecovery.Morita.Table
end
