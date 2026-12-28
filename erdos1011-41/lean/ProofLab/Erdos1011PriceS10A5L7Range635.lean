import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range635Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range635Table : List Erdos1011PriceWitness := [
  ⟨635, 1, 6, 6, 52⟩,
  ⟨635, 2, 6, 4, 52⟩,
  ⟨635, 8, 6, 4, 52⟩,
  ⟨635, 9, 6, 6, 84⟩,
  ⟨635, 10, 6, 6, 84⟩,
  ⟨635, 16, 6, 6, 52⟩,
  ⟨635, 17, 6, 8, 84⟩,
  ⟨635, 18, 6, 6, 84⟩,
  ⟨635, 32, 6, 6, 52⟩,
  ⟨635, 33, 6, 8, 84⟩,
  ⟨635, 34, 6, 6, 84⟩,
  ⟨635, 40, 6, 6, 84⟩,
  ⟨635, 41, 6, 8, 106⟩,
  ⟨635, 42, 6, 8, 106⟩,
  ⟨635, 64, 6, 6, 52⟩,
  ⟨635, 66, 6, 6, 84⟩,
  ⟨635, 72, 6, 6, 84⟩,
  ⟨635, 74, 6, 8, 106⟩,
  ⟨635, 80, 6, 8, 84⟩,
  ⟨635, 82, 6, 8, 106⟩,
  ⟨635, 512, 6, 6, 52⟩,
  ⟨635, 513, 6, 8, 84⟩,
  ⟨635, 514, 6, 6, 84⟩,
  ⟨635, 520, 6, 6, 84⟩,
  ⟨635, 521, 6, 8, 106⟩,
  ⟨635, 522, 6, 8, 106⟩,
  ⟨635, 528, 6, 8, 84⟩,
  ⟨635, 529, 4, 10, 102⟩,
  ⟨635, 530, 6, 8, 106⟩,
  ⟨635, 544, 6, 8, 84⟩,
  ⟨635, 545, 4, 10, 104⟩,
  ⟨635, 546, 6, 8, 106⟩,
  ⟨635, 552, 6, 8, 106⟩,
  ⟨635, 553, 4, 10, 112⟩,
  ⟨635, 554, 5, 10, 118⟩,
  ⟨635, 576, 6, 8, 84⟩,
  ⟨635, 578, 6, 8, 106⟩,
  ⟨635, 584, 6, 8, 106⟩,
  ⟨635, 586, 5, 10, 118⟩,
  ⟨635, 592, 4, 10, 104⟩,
  ⟨635, 594, 4, 10, 112⟩,
  ⟨636, 4, 8, 6, 48⟩,
  ⟨636, 8, 8, 8, 48⟩,
  ⟨636, 16, 8, 8, 48⟩,
  ⟨636, 20, 6, 8, 80⟩,
  ⟨636, 32, 8, 8, 48⟩,
  ⟨636, 36, 6, 8, 80⟩,
  ⟨636, 40, 6, 8, 80⟩,
  ⟨636, 64, 8, 6, 48⟩,
  ⟨636, 68, 6, 8, 80⟩,
  ⟨636, 72, 6, 8, 80⟩,
  ⟨636, 80, 6, 8, 80⟩,
  ⟨636, 84, 6, 8, 96⟩,
  ⟨636, 512, 8, 8, 48⟩,
  ⟨636, 516, 6, 8, 80⟩,
  ⟨636, 520, 6, 8, 80⟩,
  ⟨636, 528, 6, 8, 80⟩,
  ⟨636, 532, 6, 10, 94⟩,
  ⟨636, 544, 6, 8, 80⟩,
  ⟨636, 548, 6, 10, 94⟩,
  ⟨636, 552, 6, 10, 92⟩,
  ⟨636, 576, 6, 8, 80⟩,
  ⟨636, 580, 6, 8, 96⟩,
  ⟨636, 584, 6, 10, 94⟩,
  ⟨636, 592, 6, 10, 94⟩,
  ⟨636, 596, 6, 10, 96⟩]

theorem erdos1011PriceS10A5L7Range635Keys : erdos1011PriceS10A5L7Range635Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range635Domain 635 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range635Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range635Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range635 {R J : Nat}
    (hR : 635 ≤ R ∧ R < 637) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range635Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range635Keys erdos1011PriceS10A5L7Range635Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range635
