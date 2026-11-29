import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R3_H3_R1

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R3.H3.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R3.H3.R1
-- Credit: @idyllize
-- Kummer: the carry count is exactly the p-adic valuation of choose (2m) m (Nat.factorization_choose).

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R3_H3_R1.H1 := by
  intro p m hp
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.factorization_choose (n := 2 * m) (k := m) (b := 2 * m + 1) hp
    (by omega) (lt_of_le_of_lt (Nat.log_le_self p (2 * m)) (by omega))]
  apply le_of_eq
  congr 1
  apply Finset.filter_congr
  intro r _
  rw [show 2 * m - m = m by omega, two_mul]
