import OMAReductions.R_opg_sets_with_distinct_subset_sums_R1

/-!
# Step `opg-sets-with-distinct-subset-sums.R1.H1`: superincreasing sets have `|S| ≤ log₂ n + 1`

Let `S ⊆ {1, …, n}` be superincreasing: every element of `S` is larger than the sum of all smaller
elements of `S`. Then:

* `S.sum id < 2 * max S`: apply the hypothesis to `m = max S`, where `S.erase m` is contained in
  `S.filter (· < m)`;
* the subset sums of `S` are distinct, so the map `T ↦ T.sum id` is injective on the powerset of
  `S`, and every subset sum lies in `range (S.sum id + 1)`; hence `2 ^ S.card ≤ S.sum id + 1`;
* together `2 ^ S.card ≤ 2 * n`, and taking logarithms gives
  `S.card ≤ log n / log 2 + 1`.

The cases `S.card = 0` and `S.card = 1` are immediate because `log n ≥ 0`.
-/

namespace OMA.OpgDistinctSubsetSums

open OMA.S_opg_sets_with_distinct_subset_sums

theorem superincreasing_card_le (n : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 n)
    (hd : HasDistinctSubsetSums S) (hsup : ∀ x ∈ S, (S.filter (· < x)).sum id < x) :
    (S.card : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 + 1 := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rcases Nat.lt_or_ge S.card 2 with hc | hc
  · have hcard1 : S.card ≤ 1 := by omega
    have hc' : (S.card : ℝ) ≤ 1 := by exact_mod_cast hcard1
    have hnn : (0 : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
      have hn : (0 : ℝ) ≤ Real.log (n : ℝ) := by
        rcases Nat.eq_zero_or_pos n with h | h
        · subst h
          simp
        · exact Real.log_nonneg (by exact_mod_cast h)
      positivity
    linarith
  · have hne : S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      simp at hc
    obtain ⟨m, hm⟩ : ∃ m, m = S.max' hne := ⟨_, rfl⟩
    have hmS : m ∈ S := by rw [hm]; exact S.max'_mem hne
    have hsupm : (S.filter (· < m)).sum id < m := hsup m hmS
    have hsub : S.erase m ⊆ S.filter (· < m) := by
      intro x hx
      rw [Finset.mem_erase] at hx
      exact Finset.mem_filter.2 ⟨hx.2, lt_of_le_of_ne (by rw [hm]; exact S.le_max' x hx.2) hx.1⟩
    have hle : (S.erase m).sum id ≤ (S.filter (· < m)).sum id :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    have hsum : S.sum id = (S.erase m).sum id + m := (Finset.sum_erase_add _ _ hmS).symm
    have hsumlt : S.sum id < 2 * m := by rw [hsum]; omega
    have hmle : m ≤ n := (Finset.mem_Icc.1 (hS hmS)).2
    have hnpos : 0 < n := lt_of_lt_of_le (Finset.mem_Icc.1 (hS hmS)).1 hmle
    have hinj : Set.InjOn (fun T : Finset ℕ => T.sum id) (S.powerset : Set (Finset ℕ)) := by
      intro A hA B hB hAB
      exact hd A B (Finset.mem_powerset.1 (Finset.mem_coe.1 hA))
        (Finset.mem_powerset.1 (Finset.mem_coe.1 hB)) hAB
    have hmaps : Set.MapsTo (fun T : Finset ℕ => T.sum id)
        (S.powerset : Set (Finset ℕ)) (Finset.range (S.sum id + 1) : Set ℕ) := by
      intro T hT
      have hTS : T ⊆ S := Finset.mem_powerset.1 (Finset.mem_coe.1 hT)
      have hle' : T.sum id ≤ S.sum id :=
        Finset.sum_le_sum_of_subset_of_nonneg (f := id) hTS (fun _ _ _ => Nat.zero_le _)
      exact Finset.mem_range.2 (Nat.lt_succ_of_le hle')
    have hcard := Finset.card_le_card_of_injOn (fun T : Finset ℕ => T.sum id) hmaps hinj
    rw [Finset.card_powerset, Finset.card_range] at hcard
    have hfinal : 2 ^ S.card ≤ 2 * n := by omega
    have hcast : ((2 : ℝ) ^ S.card) ≤ 2 * (n : ℝ) := by
      have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
      have := (Nat.cast_le (α := ℝ)).2 hfinal
      push_cast at this
      linarith [this]
    have hn0 : (n : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hnpos)
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ S.card) hcast
    rw [Real.log_pow, Real.log_mul (by norm_num) hn0] at hlog
    have hstep : (S.card : ℝ) ≤ (Real.log (n : ℝ) + Real.log 2) / Real.log 2 := by
      rw [le_div_iff₀ hlog2]
      linarith
    calc (S.card : ℝ) ≤ (Real.log (n : ℝ) + Real.log 2) / Real.log 2 := hstep
      _ = Real.log (n : ℝ) / Real.log 2 + 1 := by rw [add_div, div_self (ne_of_gt hlog2)]

end OMA.OpgDistinctSubsetSums

theorem OMA.solution : OMA.R_opg_sets_with_distinct_subset_sums_R1.H1 :=
  OMA.OpgDistinctSubsetSums.superincreasing_card_le
