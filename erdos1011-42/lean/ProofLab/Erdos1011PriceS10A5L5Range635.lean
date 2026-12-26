import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range635Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range635Table : List Erdos1011PriceWitness := [
  ⟨635, 1, 6, 6, 52⟩,
  ⟨635, 2, 6, 4, 52⟩,
  ⟨635, 8, 6, 4, 52⟩,
  ⟨635, 9, 6, 6, 84⟩,
  ⟨635, 10, 6, 6, 84⟩,
  ⟨635, 16, 6, 6, 52⟩,
  ⟨635, 18, 6, 6, 84⟩,
  ⟨635, 32, 6, 6, 52⟩,
  ⟨635, 33, 6, 8, 84⟩,
  ⟨635, 34, 6, 6, 84⟩,
  ⟨635, 40, 6, 6, 84⟩,
  ⟨635, 41, 6, 8, 106⟩,
  ⟨635, 42, 6, 8, 106⟩,
  ⟨635, 48, 6, 8, 84⟩,
  ⟨635, 50, 6, 8, 106⟩,
  ⟨635, 64, 6, 6, 52⟩,
  ⟨635, 65, 6, 8, 84⟩,
  ⟨635, 66, 6, 6, 84⟩,
  ⟨635, 72, 6, 6, 84⟩,
  ⟨635, 73, 6, 8, 106⟩,
  ⟨635, 74, 6, 8, 106⟩,
  ⟨635, 80, 6, 8, 84⟩,
  ⟨635, 82, 6, 8, 106⟩,
  ⟨635, 96, 6, 8, 84⟩,
  ⟨635, 97, 4, 10, 104⟩,
  ⟨635, 98, 6, 8, 106⟩,
  ⟨635, 104, 6, 8, 106⟩,
  ⟨635, 105, 4, 10, 112⟩,
  ⟨635, 106, 5, 10, 118⟩,
  ⟨635, 112, 4, 10, 104⟩,
  ⟨635, 114, 4, 10, 112⟩,
  ⟨635, 512, 6, 6, 52⟩,
  ⟨635, 513, 6, 8, 84⟩,
  ⟨635, 514, 6, 6, 84⟩,
  ⟨635, 520, 6, 6, 84⟩,
  ⟨635, 521, 6, 8, 106⟩,
  ⟨635, 522, 6, 8, 106⟩,
  ⟨635, 528, 6, 8, 84⟩,
  ⟨635, 530, 6, 8, 106⟩,
  ⟨635, 544, 6, 8, 84⟩,
  ⟨635, 545, 4, 10, 104⟩,
  ⟨635, 546, 6, 8, 106⟩,
  ⟨635, 552, 6, 8, 106⟩,
  ⟨635, 553, 4, 10, 112⟩,
  ⟨635, 554, 5, 10, 118⟩,
  ⟨635, 560, 4, 10, 104⟩,
  ⟨635, 562, 4, 10, 112⟩,
  ⟨635, 576, 6, 8, 84⟩,
  ⟨635, 577, 4, 10, 104⟩,
  ⟨635, 578, 6, 8, 106⟩,
  ⟨635, 584, 6, 8, 106⟩,
  ⟨635, 585, 4, 10, 112⟩,
  ⟨635, 586, 5, 10, 118⟩,
  ⟨635, 592, 4, 10, 104⟩,
  ⟨635, 594, 4, 10, 112⟩,
  ⟨635, 608, 4, 10, 102⟩,
  ⟨635, 609, 4, 10, 102⟩,
  ⟨635, 610, 4, 10, 110⟩,
  ⟨635, 616, 4, 10, 110⟩,
  ⟨635, 617, 4, 10, 102⟩,
  ⟨635, 618, 4, 10, 110⟩,
  ⟨635, 624, 4, 10, 102⟩,
  ⟨635, 626, 4, 10, 102⟩]

theorem erdos1011PriceS10A5L5Range635Keys : erdos1011PriceS10A5L5Range635Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range635Domain 635 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range635Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range635Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range635 {R J : Nat}
    (hR : 635 ≤ R ∧ R < 636) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range635Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range635Keys erdos1011PriceS10A5L5Range635Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range635
