import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H1_R1
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Hecke multiplicativity and prime-power recurrences

`H2` of the parent reduction: a normalized coefficient system satisfying the
weight-two Hecke product formula has multiplicative coefficients at coprime
indices, together with the two prime-power recurrences (split according to
whether the prime divides the level). Pure divisor algebra.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H1_R1_H2

open Finset

/-- At coprime indices the Hecke sum collapses to the single divisor `1`. -/
private theorem mul_of_coprime {a : ℕ → ℂ} {N m n : ℕ}
    (h : ∀ m n : ℕ, a m * a n = ∑ d ∈ (m.gcd n).divisors,
      if d.Coprime N then (d : ℂ) * a (m * n / d ^ 2) else 0)
    (hmn : m.Coprime n) : a (m * n) = a m * a n := by
  have hg : m.gcd n = 1 := hmn
  have hsum := h m n
  rw [hg, Nat.divisors_one, Finset.sum_singleton] at hsum
  rw [if_pos (Nat.coprime_one_left N)] at hsum
  simpa using hsum.symm

/-- The Hecke sum at `(p, p ^ (r+1))` is the sum over the divisors `1` and `p`. -/
private theorem hecke_sum_p {a : ℕ → ℂ} {N : ℕ}
    (h : ∀ m n : ℕ, a m * a n = ∑ d ∈ (m.gcd n).divisors,
      if d.Coprime N then (d : ℂ) * a (m * n / d ^ 2) else 0)
    {p r : ℕ} (hp : p.Prime) :
    a p * a (p ^ (r + 1)) = ∑ d ∈ ({1, p} : Finset ℕ),
      if d.Coprime N then (d : ℂ) * a (p * p ^ (r + 1) / d ^ 2) else 0 := by
  have hdvd : p ∣ p ^ (r + 1) := dvd_pow_self p (by omega)
  have hsum := h p (p ^ (r + 1))
  rw [Nat.gcd_eq_left hdvd, hp.divisors] at hsum
  exact hsum

/-- The exponent identity behind the recurrences. -/
private theorem pow_div_shift (p r : ℕ) (hp : 0 < p) :
    p * p ^ (r + 1) / p ^ 2 = p ^ r := by
  have hmul : p * p ^ (r + 1) = p ^ r * p ^ 2 := by
    rw [← pow_succ' p (r + 1), ← pow_add]
  calc p * p ^ (r + 1) / p ^ 2 = (p ^ r * p ^ 2) / p ^ 2 := by rw [hmul]
    _ = p ^ r := Nat.mul_div_cancel _ (pow_pos hp 2)

theorem hecke_recurrences (a : ℕ → ℂ) (N : ℕ) (ha : a 1 = 1)
    (h : ∀ m n : ℕ, a m * a n = ∑ d ∈ (m.gcd n).divisors,
      if d.Coprime N then (d : ℂ) * a (m * n / d ^ 2) else 0) :
    (∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n) ∧
    (∀ p r : ℕ, p.Prime → ¬ p ∣ N →
      a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - p * a (p ^ r)) ∧
    (∀ p r : ℕ, p.Prime → p ∣ N → a (p ^ (r + 2)) = a p * a (p ^ (r + 1))) := by
  have hpne : ∀ p : ℕ, p.Prime → (1 : ℕ) ≠ p := by
    intro p hp h
    rw [← h] at hp
    exact hp.ne_one rfl
  refine ⟨fun m n hmn => mul_of_coprime h hmn, ?_, ?_⟩
  · intro p r hp hpN
    have hsum := hecke_sum_p h hp (p := p) (r := r)
    rw [Finset.sum_pair (hpne p hp)] at hsum
    rw [if_pos (Nat.coprime_one_left N),
      if_pos ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpN)] at hsum
    simp only [Nat.cast_one, one_mul, one_pow, Nat.div_one] at hsum
    rw [pow_div_shift p r hp.pos, ← pow_succ' p (r + 1),
      show r + 1 + 1 = r + 2 from by omega] at hsum
    exact eq_sub_iff_add_eq.mpr hsum.symm
  · intro p r hp hpN
    have hsum := hecke_sum_p h hp (p := p) (r := r)
    rw [Finset.sum_pair (hpne p hp)] at hsum
    rw [if_pos (Nat.coprime_one_left N),
      if_neg (fun hc => ((Nat.Prime.coprime_iff_not_dvd hp).mp hc) hpN)] at hsum
    simp only [Nat.cast_one, one_mul, one_pow, Nat.div_one, add_zero] at hsum
    rw [← pow_succ' p (r + 1), show r + 1 + 1 = r + 2 from by omega] at hsum
    exact hsum.symm

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H1_R1_H2

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H1_R1.H2 :=
  OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H1_R1_H2.hecke_recurrences
