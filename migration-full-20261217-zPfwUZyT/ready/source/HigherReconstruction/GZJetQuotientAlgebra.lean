
import HigherReconstruction.GZJetQuotientBilin
noncomputable section
namespace HigherReconstruction.PCDual.GZ.JetQuotient
open PCTensor Topology Jacobi
open scoped Classical
universe u
variable {k S : Type u} [Field k] (length : S → ℕ) (B : Bilin k (S → k))
variable {L : Submodule k (S → k)} (A : B.Two L) (h : ∀ n, Compatible length B n)

def limitBilin : Bilin k (Limit length L) where
  one := compare length L (L.mkQ B.one)
  mul := {
    toFun x := {
      toFun y := ⟨fun n => (stageBilin length B A n (h n)).mul (x.val n) (y.val n),by
        intro n
        rw [stageMap_mul length B A h,x.property n,y.property n]⟩
      map_add' y z := Subtype.ext (funext fun n => map_add ((stageBilin length B A n (h n)).mul (x.val n)) _ _)
      map_smul' c y := Subtype.ext (funext fun n => map_smul ((stageBilin length B A n (h n)).mul (x.val n)) c _) }
    map_add' x y := LinearMap.ext fun z => Subtype.ext (funext fun n =>
      LinearMap.congr_fun (map_add (stageBilin length B A n (h n)).mul (x.val n) (y.val n)) (z.val n))
    map_smul' c x := LinearMap.ext fun z => Subtype.ext (funext fun n =>
      LinearMap.congr_fun (map_smul (stageBilin length B A n (h n)).mul c (x.val n)) (z.val n)) }
  left x := Subtype.ext (funext fun n => (stageBilin length B A n (h n)).left (x.val n))
  right x := Subtype.ext (funext fun n => (stageBilin length B A n (h n)).right (x.val n))
  assoc x y z := Subtype.ext (funext fun n =>
    (stageBilin length B A n (h n)).assoc (x.val n) (y.val n) (z.val n))

def compareAlg (closed : @IsClosed _ (sourceTopology k S) (L : Set (S → k))) :
    A.quotient.carrier.T ≃ₐ[k] (limitBilin length B A h).carrier.T :=
  A.quotient.equiv (limitBilin length B A h) (compareEquiv length L closed) (by
    intro x y
    obtain ⟨x,rfl⟩ := L.mkQ_surjective x
    obtain ⟨y,rfl⟩ := L.mkQ_surjective y
    apply Subtype.ext; funext n
    exact (stage_mul_mk length B A n (h n) x y).symm)

theorem compareAlg_homeomorph (finite : ∀ n, Finite (Short length n))
    (closed : @IsClosed _ (sourceTopology k S) (L : Set (S → k))) :
    (@Homeomorph.toEquiv _ _ (quotientTopology L) (limitTopology length L)
        (compareHomeomorph length L finite closed)) = (compareAlg length B A h closed).toEquiv := rfl

#print axioms compareAlg
#print axioms compareAlg_homeomorph
end HigherReconstruction.PCDual.GZ.JetQuotient

