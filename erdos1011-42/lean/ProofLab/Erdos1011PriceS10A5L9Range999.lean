import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range999Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range999Table : List Erdos1011PriceWitness := [
  ⟨999, 1, 4, 4, 32⟩,
  ⟨999, 2, 4, 4, 32⟩,
  ⟨999, 4, 4, 2, 32⟩,
  ⟨999, 5, 3, 5, 58⟩,
  ⟨999, 32, 4, 2, 32⟩,
  ⟨999, 33, 3, 5, 58⟩,
  ⟨999, 34, 3, 5, 58⟩,
  ⟨999, 36, 3, 4, 56⟩,
  ⟨999, 37, 3, 5, 73⟩,
  ⟨999, 64, 4, 4, 32⟩,
  ⟨999, 65, 3, 5, 58⟩,
  ⟨999, 66, 3, 5, 58⟩,
  ⟨999, 68, 3, 5, 58⟩,
  ⟨999, 69, 3, 6, 75⟩,
  ⟨999, 128, 4, 4, 32⟩,
  ⟨999, 129, 3, 5, 58⟩,
  ⟨999, 130, 3, 5, 58⟩,
  ⟨999, 132, 3, 5, 58⟩,
  ⟨999, 133, 3, 6, 75⟩,
  ⟨999, 160, 3, 5, 58⟩,
  ⟨999, 161, 3, 6, 75⟩,
  ⟨999, 162, 3, 6, 75⟩,
  ⟨999, 164, 3, 5, 73⟩,
  ⟨999, 165, 3, 7, 87⟩,
  ⟨999, 256, 4, 4, 32⟩,
  ⟨999, 258, 3, 5, 58⟩,
  ⟨999, 260, 3, 5, 58⟩,
  ⟨999, 288, 3, 5, 58⟩,
  ⟨999, 290, 3, 6, 75⟩,
  ⟨999, 292, 3, 5, 73⟩,
  ⟨999, 320, 3, 5, 58⟩,
  ⟨999, 322, 3, 7, 76⟩,
  ⟨999, 324, 3, 6, 75⟩,
  ⟨999, 512, 4, 4, 32⟩,
  ⟨999, 513, 3, 5, 58⟩,
  ⟨999, 514, 3, 5, 58⟩,
  ⟨999, 516, 3, 5, 58⟩,
  ⟨999, 517, 3, 6, 76⟩,
  ⟨999, 544, 3, 5, 58⟩,
  ⟨999, 545, 3, 6, 75⟩,
  ⟨999, 546, 3, 6, 76⟩,
  ⟨999, 548, 3, 5, 73⟩,
  ⟨999, 549, 3, 7, 87⟩,
  ⟨999, 576, 3, 5, 58⟩,
  ⟨999, 577, 3, 6, 76⟩,
  ⟨999, 578, 3, 7, 76⟩,
  ⟨999, 580, 3, 6, 76⟩,
  ⟨999, 581, 3, 8, 89⟩,
  ⟨999, 640, 3, 5, 58⟩,
  ⟨999, 641, 3, 7, 76⟩,
  ⟨999, 642, 3, 6, 76⟩,
  ⟨999, 644, 3, 6, 75⟩,
  ⟨999, 645, 3, 8, 89⟩,
  ⟨999, 672, 3, 6, 76⟩,
  ⟨999, 673, 3, 8, 89⟩,
  ⟨999, 674, 3, 8, 89⟩,
  ⟨999, 676, 3, 7, 87⟩,
  ⟨999, 677, 3, 8, 97⟩,
  ⟨999, 768, 3, 5, 58⟩,
  ⟨999, 770, 3, 7, 76⟩,
  ⟨999, 772, 3, 6, 75⟩,
  ⟨999, 800, 3, 6, 75⟩,
  ⟨999, 802, 3, 8, 89⟩,
  ⟨999, 804, 3, 7, 87⟩,
  ⟨999, 832, 3, 7, 76⟩,
  ⟨999, 834, 3, 8, 90⟩,
  ⟨999, 836, 3, 8, 89⟩]

theorem erdos1011PriceS10A5L9Range999Keys : erdos1011PriceS10A5L9Range999Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range999Domain 999 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range999Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range999Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range999 {R J : Nat}
    (hR : 999 ≤ R ∧ R < 1000) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range999Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range999Keys erdos1011PriceS10A5L9Range999Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range999
