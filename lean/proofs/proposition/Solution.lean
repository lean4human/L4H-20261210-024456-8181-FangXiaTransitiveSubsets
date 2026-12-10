-- trureturing-ref: 60e05b8f00446405fcf3d4251896a4c004852ef7
import Target
import D5.S3.Combinatorics.Permutation.FangXiaTransitiveSubsets

open D5.S3.Combinatorics.Permutation.FangXiaTransitiveSubsets (HookPartition)

private def fangXiaCopyPartition {n k : ℕ} (p : HookPartition n k) :
    FangXiaHookPartition n k where
  head := p.head
  singletonBlock := p.singletonBlock
  head_card := p.head_card
  head_nonempty := p.head_nonempty
  singleton_card := p.singleton_card
  head_disjoint := p.head_disjoint
  singletons_disjoint := p.singletons_disjoint
  cover := p.cover

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro hTarget
  apply D5.S3.Combinatorics.Permutation.FangXiaTransitiveSubsets.result
  unfold D5.S3.Combinatorics.Permutation.FangXiaTransitiveSubsets.claim
  unfold wishpool_target_prop at hTarget
  obtain ⟨N, hN⟩ := hTarget
  refine ⟨N, ?_⟩
  intro n hn Y hY
  apply hN n hn Y
  obtain ⟨r, hr, hcount⟩ := hY
  refine ⟨r, hr, ?_⟩
  intro source target
  exact hcount (fangXiaCopyPartition source) (fangXiaCopyPartition target)
