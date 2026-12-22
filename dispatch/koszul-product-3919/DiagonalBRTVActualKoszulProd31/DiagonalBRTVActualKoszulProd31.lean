import HigherReconstruction.DiagonalBRTVNativeKoszulCategory31

/-! Actual binary direct sums in the finite bounded K category.
All carriers are the real termwise product, with the original signed
differential on each term and diagonal ε-action. This provides a
bounded cylinder without adding a categorical choice or a new model. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian DiagonalTower BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable (A B : KoszulBounded31 F)

def nativeKoszulProdBase31 : BoundedCoh (P k I) where
  cochain :=
    { X := fun i => A.base.cochain.X i × B.base.cochain.X i
      d := fun i => (A.base.cochain.d i).prodMap (B.base.cochain.d i)
      dd := fun i x => Prod.ext (A.base.cochain.dd i x.1) (B.base.cochain.dd i x.2) }
  finiteTerm i := by
    change Module.Finite (P k I) (A.base.cochain.X i × B.base.cochain.X i)
    letI := A.base.finiteTerm i
    letI := B.base.finiteTerm i
    first
    | infer_instance
    | obtain ⟨m,u,hu⟩ := Module.Finite.exists_fin' (P k I) (A.base.cochain.X i)
      obtain ⟨n,v,hv⟩ := Module.Finite.exists_fin' (P k I) (B.base.cochain.X i)
      let p : ((Fin m ⊕ Fin n) → P k I) →ₗ[P k I] (Fin m → P k I) :=
        ⟨⟨fun z j => z (.inl j),fun _ _ => rfl⟩,fun _ _ => rfl⟩
      let q : ((Fin m ⊕ Fin n) → P k I) →ₗ[P k I] (Fin n → P k I) :=
        ⟨⟨fun z j => z (.inr j),fun _ _ => rfl⟩,fun _ _ => rfl⟩
      refine Module.Finite.of_surjective ((u.comp p).prod (v.comp q)) ?_
      rintro ⟨x,y⟩
      obtain ⟨x',hx⟩ := hu x
      obtain ⟨y',hy⟩ := hv y
      exact ⟨Sum.elim x' y',Prod.ext hx hy⟩
  lower := min A.base.lower B.base.lower
  upper := max A.base.upper B.base.upper
  outside i h := by
    have hA : i < A.base.lower ∨ A.base.upper < i := by
      rcases h with h|h
      · exact .inl (lt_of_lt_of_le h (min_le_left _ _))
      · exact .inr (lt_of_le_of_lt (le_max_left _ _) h)
    have hB : i < B.base.lower ∨ B.base.upper < i := by
      rcases h with h|h
      · exact .inl (lt_of_lt_of_le h (min_le_right _ _))
      · exact .inr (lt_of_le_of_lt (le_max_right _ _) h)
    letI := A.base.outside i hA
    letI := B.base.outside i hB
    infer_instance

theorem nativeKoszulProd_cast31 {i j : ℤ} (e : i=j)
    (x : (nativeKoszulProdBase31 A B).cochain.X i) :
    castComponent (nativeKoszulProdBase31 A B) e x =
      (castComponent A.base e x.1,castComponent B.base e x.2) := by
  cases e
  rfl

def nativeKoszulProdH31 :
    Homogeneous (nativeKoszulProdBase31 A B) (nativeKoszulProdBase31 A B) (-1) :=
  fun i => (A.action.h i).prodMap (B.action.h i)

theorem nativeKoszulProdH_app31 (i : ℤ) (x : (nativeKoszulProdBase31 A B).cochain.X i) :
    nativeKoszulProdH31 A B i x = (A.action.h i x.1,B.action.h i x.2) := rfl

theorem nativeKoszulProd_hsq31 : compose (nativeKoszulProdH31 A B) (nativeKoszulProdH31 A B) = 0 := by
  funext i
  apply LinearMap.ext
  intro x
  rw [compose_eval,nativeKoszulProdH_app31,nativeKoszulProdH_app31,nativeKoszulProd_cast31]
  exact Prod.ext (LinearMap.congr_fun (congrFun A.action.hsq i) x.1)
    (LinearMap.congr_fun (congrFun B.action.hsq i) x.2)

theorem nativeKoszulProd_dh31 :
    delta (-1) (nativeKoszulProdH31 A B) = F • idHom (nativeKoszulProdBase31 A B) := by
  funext i
  apply LinearMap.ext
  intro x
  rw [delta_eval,nativeKoszulProdH_app31,nativeKoszulProdH_app31,
    nativeKoszulProd_cast31,nativeKoszulProd_cast31]
  exact Prod.ext (LinearMap.congr_fun (congrFun A.action.dh i) x.1)
    (LinearMap.congr_fun (congrFun B.action.dh i) x.2)

def nativeKoszulProd31 : KoszulBounded31 F where
  base := nativeKoszulProdBase31 A B
  action := ⟨nativeKoszulProdH31 A B,nativeKoszulProd_hsq31 A B,nativeKoszulProd_dh31 A B⟩

def nativeKoszulProd_fst31 : nativeKoszulProd31 A B ⟶ A :=
  ⟨⟨fun _ => LinearMap.fst _ _ _,fun _ _ => rfl⟩,fun _ _ => rfl⟩

def nativeKoszulProd_snd31 : nativeKoszulProd31 A B ⟶ B :=
  ⟨⟨fun _ => LinearMap.snd _ _ _,fun _ _ => rfl⟩,fun _ _ => rfl⟩

variable {A B} {C : KoszulBounded31 F}

def nativeKoszulProd_pair31 (f : C ⟶ A) (g : C ⟶ B) : C ⟶ nativeKoszulProd31 A B :=
  ⟨⟨fun i => (f.val.app i).prod (g.val.app i),
      fun i x => Prod.ext (f.val.comm i x) (g.val.comm i x)⟩,
    fun i x => Prod.ext (f.property i x) (g.property i x)⟩

def nativeKoszulZero31 : A ⟶ B :=
  ⟨⟨fun _ => 0,fun _ _ => by change B.base.cochain.d _ 0 = 0; exact map_zero _⟩,
    fun _ _ => by change 0 = B.action.h _ 0; exact (map_zero _).symm⟩

def nativeKoszulAdd31 (f g : A ⟶ B) : A ⟶ B :=
  ⟨⟨fun i => f.val.app i + g.val.app i,fun i x => by
      change B.base.cochain.d i (f.val.app i x + g.val.app i x) =
        f.val.app (i+1) (A.base.cochain.d i x) + g.val.app (i+1) (A.base.cochain.d i x)
      rw [map_add,f.val.comm,g.val.comm]⟩,
    fun i x => by
      change f.val.app (target i (-1)) (A.action.h i x) +
        g.val.app (target i (-1)) (A.action.h i x) =
          B.action.h i (f.val.app i x + g.val.app i x)
      rw [map_add,f.property,g.property]⟩

#print axioms nativeKoszulProd31
#print axioms nativeKoszulProd_fst31
#print axioms nativeKoszulProd_pair31
#print axioms nativeKoszulZero31
#print axioms nativeKoszulAdd31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
