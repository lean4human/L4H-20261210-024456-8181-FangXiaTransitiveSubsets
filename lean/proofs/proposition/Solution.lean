import Target
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Equiv.Prod

/-!
Refutation of Fang–Xia Conjecture 4.2 for ordered hook partitions.

For every `n ≥ 4`, let `p = 0` and let `Y` consist of the even permutations fixing `p`
together with the odd permutations moving `p`. Let `k = (n - 2) / 2`, so `k + 3 ≤ n`.

* A hook partition of shape `(n - k, 1^k)` is determined by the injective tuple of its
  singleton points, and a permutation sends one partition to another exactly when it maps
  the first tuple to the second. So the multiplicity is the number of elements of `Y` that
  extend a given injective map of `k` points.
* Two points `a ≠ b` outside the tuple and different from `p` exist. Right multiplication
  by the transposition `(a b)` keeps every extension an extension, keeps the value at `p`,
  and flips the sign, so it swaps the extensions inside `Y` with those outside `Y`. Hence
  `Y` contains exactly half of the extensions. All full fibers have the same size, so the
  multiplicity is the same positive number for every pair of partitions.
* `Y` is neither the alternating group, since it contains the odd transposition `(0 1)`,
  nor the whole group, since it misses the transposition `(1 2)`.

Taking `n = max N 4` defeats any threshold `N`.

The argument is adapted from the TrureTuring declaration
`D5/S3/Combinatorics/Permutation/FangXiaTransitiveSubsets` at commit
2882afff00aba75d4fbf75339d3ca237942c4588 (Apache-2.0), restated against the target
structure `FangXiaHookPartition`.
-/

open Equiv (Perm)

private noncomputable def FangXiaHookPartition.fxPoint {n k : ℕ} (p : FangXiaHookPartition n k)
    (i : Fin k) : Fin n :=
  Classical.choose (Finset.card_eq_one.mp (p.singleton_card i))

private theorem FangXiaHookPartition.fx_singleton_eq_point {n k : ℕ}
    (p : FangXiaHookPartition n k) (i : Fin k) :
    p.singletonBlock i = {p.fxPoint i} :=
  Classical.choose_spec (Finset.card_eq_one.mp (p.singleton_card i))

/-- The unique points of the singleton blocks, in order. -/
private noncomputable def FangXiaHookPartition.fxEmbedding {n k : ℕ}
    (p : FangXiaHookPartition n k) : Fin k ↪ Fin n where
  toFun := p.fxPoint
  inj' := by
    intro i j h
    by_contra hij
    have hmem (l : Fin k) : p.fxPoint l ∈ p.singletonBlock l := by
      rw [p.fx_singleton_eq_point l]
      exact Finset.mem_singleton_self _
    have hj : p.fxPoint i ∈ p.singletonBlock j := by
      rw [h]
      exact hmem j
    exact Finset.disjoint_left.mp (p.singletons_disjoint hij) (hmem i) hj

private theorem FangXiaHookPartition.fx_singleton_eq {n k : ℕ} (p : FangXiaHookPartition n k)
    (i : Fin k) : p.singletonBlock i = {p.fxEmbedding i} :=
  p.fx_singleton_eq_point i

/-- Disjointness and coverage force the first block to be the complement. -/
private theorem FangXiaHookPartition.fx_head_eq_compl {n k : ℕ}
    (p : FangXiaHookPartition n k) :
    p.head = Finset.univ \ Finset.univ.map p.fxEmbedding := by
  apply Finset.ext
  intro a
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · intro ha hmap
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hmap
    apply Finset.disjoint_left.mp (p.head_disjoint i) ha
    rw [p.fx_singleton_eq i]
    exact Finset.mem_singleton.mpr hi.symm
  · intro ha
    rcases p.cover a with hhead | ⟨i, hi⟩
    · exact hhead
    · rw [p.fx_singleton_eq i] at hi
      exfalso
      exact ha (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, (Finset.mem_singleton.mp hi).symm⟩)

private theorem FangXiaHookPartition.fx_sends_iff {n k : ℕ} (g : Equiv.Perm (Fin n))
    (p q : FangXiaHookPartition n k) :
    FangXiaHookPartition.Sends g p q ↔ ∀ i, g (p.fxEmbedding i) = q.fxEmbedding i := by
  unfold FangXiaHookPartition.Sends
  constructor
  · intro h i
    have hi := h.2 i
    rw [p.fx_singleton_eq i, q.fx_singleton_eq i, Finset.map_singleton] at hi
    exact Finset.singleton_inj.mp hi
  · intro h
    have he : p.fxEmbedding.trans g.toEmbedding = q.fxEmbedding :=
      Function.Embedding.ext h
    refine ⟨?_, ?_⟩
    · rw [p.fx_head_eq_compl, q.fx_head_eq_compl, Finset.map_sdiff,
        Finset.map_univ_equiv, Finset.map_map, he]
    · intro i
      rw [p.fx_singleton_eq i, q.fx_singleton_eq i, Finset.map_singleton,
        Equiv.toEmbedding_apply, h i]

/-- The full fiber of permutations with the prescribed images. -/
private abbrev FxFullFiber {n k : ℕ} (source target : Fin k ↪ Fin n) :=
  {σ : Perm (Fin n) // ∀ i, σ (source i) = target i}

/-- The completions in `Y` of a prescribed tuple map. -/
private abbrev FxTupleFiber {n k : ℕ} (Y : Set (Perm (Fin n))) (source target : Fin k ↪ Fin n) :=
  {σ : FxFullFiber source target // σ.val ∈ Y}

/-- The same positive multiplicity for every ordered pair of injective tuples. -/
private def FxKTransitive {n : ℕ} (k : ℕ) (Y : Set (Perm (Fin n))) : Prop :=
  ∃ r : ℕ, 0 < r ∧ ∀ source target : Fin k ↪ Fin n, Nat.card (FxTupleFiber Y source target) = r

/-- The even permutations fixing `p` together with the odd permutations moving `p`. -/
private def fxParitySubset {n : ℕ} (p : Fin n) : Set (Perm (Fin n)) :=
  {σ | (Perm.sign σ = 1 ∧ σ p = p) ∨ (Perm.sign σ = -1 ∧ σ p ≠ p)}

private theorem fx_fullFiber_card_pos {n k : ℕ} (source target : Fin k ↪ Fin n) :
    0 < Nat.card (FxFullFiber source target) := by
  obtain ⟨σ, hσ⟩ := Perm.exists_extending_pair source target source.injective target.injective
  exact Nat.card_pos_iff.mpr ⟨⟨⟨σ, hσ⟩⟩, inferInstance⟩

private theorem fx_fullFiber_card_eq {n k : ℕ}
    (source target source' target' : Fin k ↪ Fin n) :
    Nat.card (FxFullFiber source target) = Nat.card (FxFullFiber source' target') := by
  obtain ⟨α, hα⟩ :=
    Perm.exists_extending_pair source source' source.injective source'.injective
  obtain ⟨β, hβ⟩ :=
    Perm.exists_extending_pair target target' target.injective target'.injective
  let transport := (Equiv.mulRight α⁻¹).trans (Equiv.mulLeft β)
  refine Nat.card_congr (transport.subtypeEquiv ?_)
  intro σ
  change (∀ i, σ (source i) = target i) ↔ ∀ i, (β * (σ * α⁻¹)) (source' i) = target' i
  apply forall_congr'
  intro i
  have hinv : α⁻¹ (source' i) = source i := by
    rw [← hα i]
    exact α.symm_apply_apply (source i)
  rw [Perm.mul_apply, Perm.mul_apply, hinv, ← hβ i]
  exact β.injective.eq_iff.symm

private theorem fx_exists_two_outside {n k : ℕ} (p : Fin n) (source : Fin k ↪ Fin n)
    (hk : k + 3 ≤ n) :
    ∃ a b : Fin n, a ≠ b ∧ a ∉ Set.range source ∪ {p} ∧ b ∉ Set.range source ∪ {p} := by
  let forbidden := insert p (Finset.univ.map source)
  have hcard : forbidden.card ≤ k + 1 := by
    simpa only [forbidden, Finset.card_map, Finset.card_univ, Fintype.card_fin] using
      Finset.card_insert_le p (Finset.univ.map source)
  have hfree : 1 < (forbiddenᶜ).card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  have hmem (x : Fin n) : x ∈ forbidden ↔ x ∈ Set.range source ∪ {p} := by
    simp only [forbidden, Finset.mem_insert, Finset.mem_map, Finset.mem_univ, true_and,
      Set.mem_union, Set.mem_range, Set.mem_singleton_iff, or_comm]
  obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp hfree
  exact ⟨a, b, hab, fun h => Finset.mem_compl.mp ha ((hmem a).mpr h),
    fun h => Finset.mem_compl.mp hb ((hmem b).mpr h)⟩

private theorem fx_mul_swap_mem_iff {n : ℕ} (p a b : Fin n)
    (hab : a ≠ b) (hpa : p ≠ a) (hpb : p ≠ b) (σ : Perm (Fin n)) :
    σ * Equiv.swap a b ∈ fxParitySubset p ↔ σ ∉ fxParitySubset p := by
  have hfix : (σ * Equiv.swap a b) p = σ p := by
    rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hpa hpb]
  have hneg : (-1 : ℤˣ) ≠ 1 := by decide
  simp only [fxParitySubset, Set.mem_ofPred_eq, hfix, Perm.sign_mul, Perm.sign_swap hab]
  rcases Int.units_eq_one_or (Perm.sign σ) with hs | hs
  · simp only [hs, one_mul, hneg, hneg.symm, false_and, true_and, false_or, or_false]
  · simp only [hs, Int.units_mul_self, hneg, hneg.symm, false_and, true_and, false_or, or_false,
      not_not]

private theorem fx_fullFiber_card_eq_two_mul {n k : ℕ} (p : Fin n) (hk : k + 3 ≤ n)
    (source target : Fin k ↪ Fin n) :
    Nat.card (FxFullFiber source target) =
      2 * Nat.card (FxTupleFiber (fxParitySubset p) source target) := by
  classical
  obtain ⟨a, b, hab, ha, hb⟩ := fx_exists_two_outside p source hk
  have hsa (i : Fin k) : source i ≠ a := fun h => ha (Or.inl ⟨i, h⟩)
  have hsb (i : Fin k) : source i ≠ b := fun h => hb (Or.inl ⟨i, h⟩)
  have hpa : p ≠ a := fun h => ha (Or.inr h.symm)
  have hpb : p ≠ b := fun h => hb (Or.inr h.symm)
  let flip : FxFullFiber source target → FxFullFiber source target := fun σ =>
    ⟨σ.val * Equiv.swap a b, fun i => by
      rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (hsa i) (hsb i)]
      exact σ.property i⟩
  have hinvol : Function.Involutive flip := by
    intro σ
    apply Subtype.ext
    change (σ.val * Equiv.swap a b) * Equiv.swap a b = σ.val
    exact Equiv.mul_swap_mul_self a b σ.val
  let selected (σ : FxFullFiber source target) : Prop := σ.val ∈ fxParitySubset p
  let pair : {σ // ¬selected σ} ≃ {σ // selected σ} :=
    (hinvol.toPerm flip).subtypeEquiv fun σ =>
      (fx_mul_swap_mem_iff p a b hab hpa hpb σ.val).symm
  let split : FxFullFiber source target ≃ Bool × FxTupleFiber (fxParitySubset p) source target :=
    (Equiv.sumCompl selected).symm.trans
      ((Equiv.sumCongr (Equiv.refl _) pair).trans (Equiv.boolProdEquivSum _).symm)
  have hbool : Nat.card Bool = 2 := Nat.card_eq_fintype_card.trans Fintype.card_bool
  calc
    Nat.card (FxFullFiber source target) =
        Nat.card (Bool × FxTupleFiber (fxParitySubset p) source target) := Nat.card_congr split
    _ = 2 * Nat.card (FxTupleFiber (fxParitySubset p) source target) := by
      rw [Nat.card_prod, hbool]

private theorem fx_paritySubset_transitive {n k : ℕ} (p : Fin n) (hk : k + 3 ≤ n) :
    FxKTransitive k (fxParitySubset p) := by
  let reference : Fin k ↪ Fin n := Fin.castLEEmb (by omega)
  have hhalf := fx_fullFiber_card_eq_two_mul p hk reference reference
  have hpos := fx_fullFiber_card_pos reference reference
  refine ⟨Nat.card (FxTupleFiber (fxParitySubset p) reference reference), by omega, ?_⟩
  intro source target
  have hhalf' := fx_fullFiber_card_eq_two_mul p hk source target
  have huniform := fx_fullFiber_card_eq source target reference reference
  omega

/-- Every `n ≥ 4` admits a counterexample at the conjectured transitivity. -/
private theorem fx_counterexample (n : ℕ) (hn : 4 ≤ n) :
    ∃ Y : Set (Perm (Fin n)), FxKTransitive ((n - 2) / 2) Y ∧
      Y ≠ (alternatingGroup (Fin n) : Set (Perm (Fin n))) ∧ Y ≠ Set.univ := by
  let p : Fin n := ⟨0, by omega⟩
  let a : Fin n := ⟨1, by omega⟩
  let b : Fin n := ⟨2, by omega⟩
  have hpa : p ≠ a := by simp [p, a, Fin.ext_iff]
  have hpb : p ≠ b := by simp [p, b, Fin.ext_iff]
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  have hneg : (-1 : ℤˣ) ≠ 1 := by decide
  have hmoving : Equiv.swap p a ∈ fxParitySubset p := by
    exact Or.inr ⟨Perm.sign_swap hpa, by simpa only [Equiv.swap_apply_left] using hpa.symm⟩
  have hfixing : Equiv.swap a b ∉ fxParitySubset p := by
    rintro (⟨hs, _⟩ | ⟨_, hm⟩)
    · exact hneg ((Perm.sign_swap hab).symm.trans hs)
    · exact hm (Equiv.swap_apply_of_ne_of_ne hpa hpb)
  refine ⟨fxParitySubset p, fx_paritySubset_transitive p (by omega), ?_, ?_⟩
  · intro hY
    have halt : Equiv.swap p a ∈ alternatingGroup (Fin n) := by
      simpa only [hY, SetLike.mem_coe] using hmoving
    exact hneg ((Perm.sign_swap hpa).symm.trans (Perm.mem_alternatingGroup.mp halt))
  · intro hY
    exact hfixing (hY.symm ▸ Set.mem_univ (Equiv.swap a b))

private theorem fx_partitionFiber_card_eq {n k : ℕ}
    (Y : Set (Equiv.Perm (Fin n))) (source target : FangXiaHookPartition n k) :
    Nat.card {g : Equiv.Perm (Fin n) // g ∈ Y ∧ FangXiaHookPartition.Sends g source target} =
      Nat.card (FxTupleFiber Y source.fxEmbedding target.fxEmbedding) := by
  exact Nat.card_congr
    { toFun := fun g =>
        ⟨⟨g.val, (FangXiaHookPartition.fx_sends_iff g.val source target).mp g.property.2⟩,
          g.property.1⟩
      invFun := fun g =>
        ⟨g.val.val, g.property,
          (FangXiaHookPartition.fx_sends_iff g.val.val source target).mpr g.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  rintro ⟨N, hN⟩
  let n := max N 4
  have hn : 4 ≤ n := le_max_right N 4
  obtain ⟨Y, ⟨r, hr, hcount⟩, hAlt, hSym⟩ := fx_counterexample n hn
  refine (hN n (le_max_left N 4) Y ?_).elim hAlt hSym
  refine ⟨r, hr, ?_⟩
  intro source target
  exact (fx_partitionFiber_card_eq Y source target).trans (hcount _ _)
