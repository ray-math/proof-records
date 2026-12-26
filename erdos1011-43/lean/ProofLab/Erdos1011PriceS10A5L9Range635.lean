import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range635Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range635Table : List Erdos1011PriceWitness := [
  ⟨635, 1, 6, 4, 42⟩,
  ⟨635, 2, 6, 4, 40⟩,
  ⟨635, 8, 6, 4, 40⟩,
  ⟨635, 9, 4, 4, 66⟩,
  ⟨635, 10, 4, 4, 68⟩,
  ⟨635, 16, 4, 6, 42⟩,
  ⟨635, 17, 4, 6, 64⟩,
  ⟨635, 18, 4, 6, 64⟩,
  ⟨635, 32, 4, 6, 42⟩,
  ⟨635, 33, 4, 6, 64⟩,
  ⟨635, 34, 4, 6, 64⟩,
  ⟨635, 40, 4, 6, 64⟩,
  ⟨635, 41, 4, 6, 80⟩,
  ⟨635, 42, 4, 6, 82⟩,
  ⟨635, 64, 6, 4, 42⟩,
  ⟨635, 65, 4, 6, 64⟩,
  ⟨635, 66, 4, 4, 66⟩,
  ⟨635, 72, 4, 4, 66⟩,
  ⟨635, 73, 4, 6, 78⟩,
  ⟨635, 74, 4, 6, 82⟩,
  ⟨635, 80, 4, 6, 64⟩,
  ⟨635, 81, 4, 6, 80⟩,
  ⟨635, 82, 4, 6, 80⟩,
  ⟨635, 512, 4, 6, 42⟩,
  ⟨635, 513, 4, 6, 64⟩,
  ⟨635, 514, 4, 6, 64⟩,
  ⟨635, 520, 4, 6, 64⟩,
  ⟨635, 521, 4, 6, 80⟩,
  ⟨635, 522, 4, 6, 82⟩,
  ⟨635, 528, 4, 6, 64⟩,
  ⟨635, 529, 3, 8, 80⟩,
  ⟨635, 530, 4, 8, 80⟩,
  ⟨635, 544, 4, 6, 64⟩,
  ⟨635, 545, 4, 8, 80⟩,
  ⟨635, 546, 4, 8, 80⟩,
  ⟨635, 552, 4, 8, 80⟩,
  ⟨635, 553, 3, 8, 90⟩,
  ⟨635, 554, 4, 8, 92⟩,
  ⟨635, 576, 4, 6, 64⟩,
  ⟨635, 577, 4, 6, 80⟩,
  ⟨635, 578, 4, 6, 80⟩,
  ⟨635, 584, 4, 6, 80⟩,
  ⟨635, 585, 3, 8, 88⟩,
  ⟨635, 586, 4, 8, 92⟩,
  ⟨635, 592, 4, 8, 80⟩,
  ⟨635, 593, 3, 8, 87⟩,
  ⟨635, 594, 3, 8, 90⟩,
  ⟨636, 4, 6, 4, 36⟩,
  ⟨636, 8, 6, 6, 36⟩,
  ⟨636, 16, 6, 6, 36⟩,
  ⟨636, 20, 6, 6, 62⟩,
  ⟨636, 32, 6, 6, 36⟩,
  ⟨636, 36, 6, 6, 62⟩,
  ⟨636, 40, 4, 8, 64⟩,
  ⟨636, 64, 6, 4, 36⟩,
  ⟨636, 68, 6, 6, 60⟩,
  ⟨636, 72, 6, 6, 62⟩,
  ⟨636, 80, 6, 6, 62⟩,
  ⟨636, 84, 4, 8, 78⟩,
  ⟨636, 512, 6, 6, 36⟩,
  ⟨636, 516, 6, 6, 62⟩,
  ⟨636, 520, 4, 8, 64⟩,
  ⟨636, 528, 4, 8, 64⟩,
  ⟨636, 532, 4, 8, 76⟩,
  ⟨636, 544, 4, 8, 64⟩,
  ⟨636, 548, 4, 8, 76⟩,
  ⟨636, 552, 4, 8, 76⟩,
  ⟨636, 576, 6, 6, 62⟩,
  ⟨636, 580, 4, 8, 78⟩,
  ⟨636, 584, 4, 8, 76⟩,
  ⟨636, 592, 4, 8, 76⟩,
  ⟨636, 596, 4, 8, 84⟩]

theorem erdos1011PriceS10A5L9Range635Keys : erdos1011PriceS10A5L9Range635Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range635Domain 635 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range635Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range635Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range635 {R J : Nat}
    (hR : 635 ≤ R ∧ R < 637) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range635Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range635Keys erdos1011PriceS10A5L9Range635Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range635
