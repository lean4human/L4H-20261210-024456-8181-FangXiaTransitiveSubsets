import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.SetTheory.Cardinal.Finite

/-- An ordered set partition of hook shape, with the large block first. -/
structure FangXiaHookPartition (n k : ℕ) where
  head : Finset (Fin n)
  singletonBlock : Fin k → Finset (Fin n)
  head_card : head.card = n - k
  head_nonempty : head.Nonempty
  singleton_card : ∀ i, (singletonBlock i).card = 1
  head_disjoint : ∀ i, Disjoint head (singletonBlock i)
  singletons_disjoint : ∀ ⦃i j⦄, i ≠ j → Disjoint (singletonBlock i) (singletonBlock j)
  cover : ∀ a, a ∈ head ∨ ∃ i, a ∈ singletonBlock i

/-- A permutation carries each source block to the corresponding target block. -/
def FangXiaHookPartition.Sends {n k : ℕ} (g : Equiv.Perm (Fin n))
    (source target : FangXiaHookPartition n k) : Prop :=
  source.head.map g.toEmbedding = target.head ∧
    ∀ i, (source.singletonBlock i).map g.toEmbedding = target.singletonBlock i

/-- Fang–Xia Conjecture 4.2 with the common positive multiplicity of Definition 1.3. -/
def wishpool_target_prop : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ Y : Set (Equiv.Perm (Fin n)),
    (∃ r : ℕ, 0 < r ∧ ∀ source target : FangXiaHookPartition n ((n - 2) / 2),
      Nat.card {g : Equiv.Perm (Fin n) // g ∈ Y ∧ FangXiaHookPartition.Sends g source target} = r) →
    Y = (alternatingGroup (Fin n) : Set (Equiv.Perm (Fin n))) ∨ Y = Set.univ
