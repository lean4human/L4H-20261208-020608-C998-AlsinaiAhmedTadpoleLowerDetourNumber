-- trureturing-ref: 4ba5dfd8a2eae1889efb6c6b05417ce6d8e3ef83
import Target
import D5.S3.Combinatorics.Graph.Tadpole.LowerDetourNumber

open scoped BigOperators

private abbrev toUpstreamIndex {m : ℕ} (p : TadpoleTarget.Index m) :
    AlsinaiAhmed.Tadpole.CandidateIndex m :=
  ⟨p.1, p.2.1, p.2.2⟩

private theorem toUpstreamIndex_injective (m : ℕ) :
    Function.Injective (@toUpstreamIndex m) := by
  rintro ⟨C, a, s⟩ ⟨D, b, t⟩ h
  cases h
  rfl

private theorem upstreamIndices (m n : ℕ) :
    AlsinaiAhmed.Tadpole.candidateIndices m n =
      (TadpoleTarget.indices m n).image toUpstreamIndex := rfl

private theorem extensionCount_eq {m n : ℕ} (p : TadpoleTarget.Index m) :
    TadpoleTarget.extensionCount n p =
      AlsinaiAhmed.Tadpole.candidateExtensionCount n (toUpstreamIndex p) := by
  rw [AlsinaiAhmed.Tadpole.candidateExtensionCount, upstreamIndices, Finset.sum_image]
  · rfl
  · exact fun _ _ _ _ h => toUpstreamIndex_injective m h

private theorem retainedWeights_eq (m n : ℕ) :
    TadpoleTarget.retainedWeights m n = AlsinaiAhmed.Tadpole.retainedCandidateOrders m n := by
  ext k
  simp only [TadpoleTarget.retainedWeights, AlsinaiAhmed.Tadpole.retainedCandidateOrders,
    upstreamIndices, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨p, ⟨hp, he⟩, hk⟩
    exact ⟨toUpstreamIndex p, ⟨⟨p, hp, rfl⟩, (extensionCount_eq p).symm.trans he⟩, hk⟩
  · rintro ⟨_, ⟨⟨p, hp, rfl⟩, he⟩, hk⟩
    exact ⟨p, ⟨hp, (extensionCount_eq p).trans he⟩, hk⟩

private theorem indicatorFormula_eq (m n : ℕ) (hm : 3 ≤ m) (hn : 1 ≤ n) :
    TadpoleTarget.indicatorFormula m n = AlsinaiAhmed.Tadpole.lowerNumber m n := by
  rw [AlsinaiAhmed.Tadpole.lowerNumber_eq_indicatorSum hm hn, TadpoleTarget.indicatorFormula]
  apply congrArg (fun q : ℕ => 1 + q)
  apply Finset.sum_congr rfl
  intro k _
  change AlsinaiAhmed.Tadpole.FiniteCandidates.zeroIndicator _ =
    AlsinaiAhmed.Tadpole.FiniteCandidates.zeroIndicator _
  apply congrArg AlsinaiAhmed.Tadpole.FiniteCandidates.zeroIndicator
  rw [upstreamIndices, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro p _
    rw [← extensionCount_eq p]
    rfl
  · exact fun _ _ _ _ h => toUpstreamIndex_injective m h

theorem wishpool_solution : wishpool_target_prop := by
  intro m n hm hn
  dsimp only []
  rw [indicatorFormula_eq m n hm hn]
  refine ⟨AlsinaiAhmed.Tadpole.isLeast_maximalOrders_lowerNumber hm hn, ?_⟩
  have hweights := retainedWeights_eq m n
  have hne := hweights.symm ▸ AlsinaiAhmed.Tadpole.retainedCandidateOrders_nonempty hm hn
  refine ⟨hne, ?_⟩
  have hleast : IsLeast (↑(TadpoleTarget.retainedWeights m n) : Set ℕ)
      (AlsinaiAhmed.Tadpole.lowerNumber m n) := by
    rw [hweights, AlsinaiAhmed.Tadpole.lowerNumber_eq_min hm hn]
    exact Finset.isLeast_min' _ _
  exact hleast.unique (Finset.isLeast_min' _ _)
