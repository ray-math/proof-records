import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range831Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range831Table : List Erdos1011PriceWitness := [
  ⟨831, 1, 4, 4, 32⟩,
  ⟨831, 2, 4, 4, 32⟩,
  ⟨831, 4, 4, 4, 32⟩,
  ⟨831, 5, 3, 5, 58⟩,
  ⟨831, 8, 4, 4, 32⟩,
  ⟨831, 9, 3, 5, 58⟩,
  ⟨831, 10, 3, 5, 58⟩,
  ⟨831, 16, 4, 4, 32⟩,
  ⟨831, 17, 3, 5, 58⟩,
  ⟨831, 18, 3, 5, 58⟩,
  ⟨831, 20, 3, 5, 58⟩,
  ⟨831, 21, 3, 7, 76⟩,
  ⟨831, 32, 4, 2, 32⟩,
  ⟨831, 33, 3, 5, 58⟩,
  ⟨831, 34, 3, 5, 58⟩,
  ⟨831, 36, 3, 5, 58⟩,
  ⟨831, 37, 3, 6, 75⟩,
  ⟨831, 40, 3, 5, 58⟩,
  ⟨831, 41, 3, 6, 75⟩,
  ⟨831, 42, 3, 6, 75⟩,
  ⟨831, 256, 4, 2, 32⟩,
  ⟨831, 258, 3, 5, 58⟩,
  ⟨831, 260, 3, 5, 58⟩,
  ⟨831, 264, 3, 5, 58⟩,
  ⟨831, 266, 3, 6, 75⟩,
  ⟨831, 272, 3, 5, 58⟩,
  ⟨831, 274, 3, 6, 75⟩,
  ⟨831, 276, 3, 6, 75⟩,
  ⟨831, 288, 3, 4, 56⟩,
  ⟨831, 290, 3, 5, 73⟩,
  ⟨831, 292, 3, 5, 73⟩,
  ⟨831, 296, 3, 5, 73⟩,
  ⟨831, 298, 3, 7, 87⟩,
  ⟨831, 512, 4, 4, 32⟩,
  ⟨831, 513, 3, 5, 58⟩,
  ⟨831, 514, 3, 5, 58⟩,
  ⟨831, 516, 3, 5, 58⟩,
  ⟨831, 517, 3, 7, 76⟩,
  ⟨831, 520, 3, 5, 58⟩,
  ⟨831, 521, 3, 6, 76⟩,
  ⟨831, 522, 3, 7, 76⟩,
  ⟨831, 528, 3, 5, 58⟩,
  ⟨831, 529, 3, 7, 76⟩,
  ⟨831, 530, 3, 6, 76⟩,
  ⟨831, 532, 3, 7, 76⟩,
  ⟨831, 533, 3, 8, 90⟩,
  ⟨831, 544, 3, 5, 58⟩,
  ⟨831, 545, 3, 6, 76⟩,
  ⟨831, 546, 3, 6, 75⟩,
  ⟨831, 548, 3, 6, 75⟩,
  ⟨831, 549, 3, 8, 89⟩,
  ⟨831, 552, 3, 6, 76⟩,
  ⟨831, 553, 3, 8, 89⟩,
  ⟨831, 554, 3, 8, 89⟩,
  ⟨831, 768, 3, 5, 58⟩,
  ⟨831, 770, 3, 6, 76⟩,
  ⟨831, 772, 3, 6, 75⟩,
  ⟨831, 776, 3, 6, 75⟩,
  ⟨831, 778, 3, 8, 89⟩,
  ⟨831, 784, 3, 6, 76⟩,
  ⟨831, 786, 3, 8, 89⟩,
  ⟨831, 788, 3, 8, 89⟩,
  ⟨831, 800, 3, 5, 73⟩,
  ⟨831, 802, 3, 7, 87⟩,
  ⟨831, 804, 3, 7, 87⟩,
  ⟨831, 808, 3, 7, 87⟩,
  ⟨831, 810, 3, 8, 97⟩,
  ⟨832, 64, 10, 6, 28⟩,
  ⟨832, 256, 10, 6, 28⟩,
  ⟨832, 320, 10, 8, 36⟩,
  ⟨832, 512, 6, 10, 26⟩,
  ⟨832, 576, 6, 10, 34⟩,
  ⟨832, 768, 6, 10, 34⟩,
  ⟨832, 832, 0, 10, 30⟩]

theorem erdos1011PriceS10A5L9Range831Keys : erdos1011PriceS10A5L9Range831Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range831Domain 831 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range831Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range831Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range831 {R J : Nat}
    (hR : 831 ≤ R ∧ R < 833) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range831Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range831Keys erdos1011PriceS10A5L9Range831Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range831
