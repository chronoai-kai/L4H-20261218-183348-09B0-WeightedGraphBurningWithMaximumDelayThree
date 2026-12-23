import CrossEdgeCover
import ThreePathCover

namespace YuWeightedBurning

/-- Three disjoint paths suffice at the square-root deadline once it has
at least seven rounds. Connectivity handles the two short paths that can
block assignment of the intervals separately. -/
theorem ceiling_of_three_disjoint_paths_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    {w : V → ℕ} (connected : G.Connected)
    (delays : ∀ v, w v ≤ 3) {a b : Fin 3 → V} (path : ∀ side, G.Walk (a side) (b side))
    (simple : ∀ side, (path side).IsPath)
    (disjoint : ∀ i j, i ≠ j → ∀ v, v ∈ (path i).support → v ∉ (path j).support)
    (covers : ∀ v, ∃ side, v ∈ (path side).support) :
    let k := ⌈Real.sqrt ((Fintype.card V : ℝ) * 3)⌉₊
    7 ≤ k → ∃ S : Calendar V, Legal G w S ∧ Completes G w S k := by
  classical
  let k := ⌈Real.sqrt ((Fintype.card V : ℝ) * 3)⌉₊
  change 7 ≤ k → _
  intro late
  let sizes (side : Fin 3) := (path side).length + 1
  by_cases usual : k % 3 ≠ 0 ∨ AtMostOneTwo (sizes 0) (sizes 1) (sizes 2)
  · exact ceiling_of_three_disjoint_paths delays path simple disjoint covers late usual
  have exception : ¬ AtMostOneTwo (sizes 0) (sizes 1) (sizes 2) := fun h => usual (Or.inr h)
  simp only [AtMostOneTwo, not_and_or, not_or, not_not] at exception
  let supports (i : Fin 3) := (path i).support.toFinset
  have pairwise : ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint supports := by
    intro i _ j _ ne
    simpa [supports, Finset.disjoint_left] using disjoint i j ne
  have unionEq : Finset.univ.biUnion supports = (Finset.univ : Finset V) := by
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    simpa [supports] using covers z
  have total : sizes 0 + sizes 1 + sizes 2 = Fintype.card V := by
    have count := congrArg Finset.card unionEq
    rw [Finset.card_biUnion pairwise] at count
    simpa [supports, sizes, List.toFinset_card_of_nodup (simple _).support_nodup,
      Fin.sum_univ_three] using count
  have sqrtLe : Real.sqrt ((Fintype.card V : ℝ) * 3) ≤ k := Nat.le_ceil _
  have square := Real.sq_sqrt (show 0 ≤ (Fintype.card V : ℝ) * 3 by positivity)
  have nLe : Fintype.card V * 3 ≤ k ^ 2 := by
    exact_mod_cast (show (Fintype.card V : ℝ) * 3 ≤ (k : ℝ) ^ 2 by
      nlinarith [Real.sqrt_nonneg ((Fintype.card V : ℝ) * 3)])
  have cardLe : Fintype.card V ≤ walkCapacity 3 k := by
    have weighted := nLe.trans (sq_le_weighted_walkCapacity (by decide : 0 < 3) k)
    omega
  have big : 13 ≤ Fintype.card V := by
    by_contra! small
    have smallReal : (Fintype.card V : ℝ) ≤ 12 := by
      exact_mod_cast (show Fintype.card V ≤ 12 by omega)
    have smallSqrt : Real.sqrt ((Fintype.card V : ℝ) * 3) ≤ 6 := by
      nlinarith only [square, smallReal, Real.sqrt_nonneg ((Fintype.card V : ℝ) * 3)]
    have ksmall : k ≤ 6 := Nat.ceil_le.mpr (by exact_mod_cast smallSqrt)
    omega
  have shortSupport (side : Fin 3) (small : sizes side = 2) {z : V}
      (present : z ∈ (path side).support) :
      z = (path side).getVert 0 ∨ z = (path side).getVert 1 := by
    let i := (path side).support.idxOf z
    have hi : i < sizes side := by
      simpa only [i, sizes, SimpleGraph.Walk.length_support] using List.idxOf_lt_length_iff.mpr present
    have eq : (path side).getVert i = z := (path side).getVert_support_idxOf present
    rcases (show i = 0 ∨ i = 1 by omega) with h | h
    · exact Or.inl (by simpa [h] using eq.symm)
    · exact Or.inr (by simpa [h] using eq.symm)
  have finish (spine first second : Fin 3)
      (positions : ∀ i : Fin 3, i = spine ∨ i = first ∨ i = second) (distinct : spine ≠ first)
      (hfirst : sizes first = 2) (hsecond : sizes second = 2)
      (sizeEq : sizes spine + 4 = Fintype.card V) :
      ∃ S : Calendar V, Legal G w S ∧ Completes G w S k := by
    refine delay_three_of_walk_and_two_pairs connected late (by omega : 3 ≤ sizes spine)
      (path spine).getVert ?_ delays ((path first).getVert 0) ((path first).getVert 1)
      ((path second).getVert 0) ((path second).getVert 1) ?_ ?_ ?_ ?_ (sizeEq ▸ cardLe)
    · intro i
      by_cases hi : i < (path spine).length
      · exact Or.inr ((path spine).adj_getVert_succ hi)
      · exact Or.inl (((path spine).getVert_of_length_le (i := i) (by omega)).trans
          ((path spine).getVert_of_length_le (i := i + 1) (by omega)).symm)
    · exact (path first).adj_getVert_succ (by dsimp [sizes] at hfirst; omega)
    · exact (path second).adj_getVert_succ (by dsimp [sizes] at hsecond; omega)
    · intro i _ equal
      exact disjoint spine first distinct _ ((path spine).getVert_mem_support i)
        (equal.symm ▸ (path first).getVert_mem_support 0)
    · intro z
      obtain ⟨i, present⟩ := covers z
      rcases positions i with rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨(path i).support.idxOf z,
          by simpa only [sizes, SimpleGraph.Walk.length_support] using
            List.idxOf_lt_length_iff.mpr present, (path i).getVert_support_idxOf present⟩)))
      · have small := shortSupport i hfirst present
        tauto
      · have small := shortSupport i hsecond present
        tauto
  rcases exception with ⟨a0, a1⟩ | ⟨a0, a2⟩ | ⟨a1, a2⟩
  · exact finish 2 0 1 (by intro i; fin_cases i <;> decide) (by decide) a0 a1 (by omega)
  · exact finish 1 0 2 (by intro i; fin_cases i <;> decide) (by decide) a0 a2 (by omega)
  · exact finish 0 1 2 (by intro i; fin_cases i <;> decide) (by decide) a1 a2 (by omega)

end YuWeightedBurning

#print axioms YuWeightedBurning.ceiling_of_three_disjoint_paths_connected
