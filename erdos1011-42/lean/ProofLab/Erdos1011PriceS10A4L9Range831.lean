import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range831Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range831Table : List Erdos1011PriceWitness := [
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
  ⟨831, 21, 3, 6, 75⟩,
  ⟨831, 32, 4, 2, 32⟩,
  ⟨831, 33, 3, 5, 58⟩,
  ⟨831, 34, 3, 5, 58⟩,
  ⟨831, 36, 3, 5, 58⟩,
  ⟨831, 37, 3, 6, 74⟩,
  ⟨831, 40, 3, 5, 58⟩,
  ⟨831, 41, 3, 6, 74⟩,
  ⟨831, 42, 3, 6, 74⟩,
  ⟨831, 256, 4, 2, 32⟩,
  ⟨831, 258, 3, 5, 58⟩,
  ⟨831, 260, 3, 5, 58⟩,
  ⟨831, 264, 3, 5, 58⟩,
  ⟨831, 266, 3, 6, 74⟩,
  ⟨831, 272, 3, 5, 58⟩,
  ⟨831, 274, 3, 6, 74⟩,
  ⟨831, 276, 3, 6, 74⟩,
  ⟨831, 288, 3, 4, 56⟩,
  ⟨831, 290, 3, 5, 73⟩,
  ⟨831, 292, 3, 5, 73⟩,
  ⟨831, 296, 3, 5, 73⟩,
  ⟨831, 298, 3, 6, 86⟩,
  ⟨831, 512, 4, 4, 32⟩,
  ⟨831, 513, 3, 5, 58⟩,
  ⟨831, 514, 3, 5, 58⟩,
  ⟨831, 516, 3, 5, 58⟩,
  ⟨831, 517, 3, 6, 75⟩,
  ⟨831, 520, 3, 5, 58⟩,
  ⟨831, 521, 3, 6, 75⟩,
  ⟨831, 522, 3, 6, 75⟩,
  ⟨831, 528, 3, 5, 58⟩,
  ⟨831, 529, 3, 6, 75⟩,
  ⟨831, 530, 3, 6, 75⟩,
  ⟨831, 532, 3, 6, 75⟩,
  ⟨831, 533, 3, 8, 86⟩,
  ⟨831, 544, 3, 5, 58⟩,
  ⟨831, 545, 3, 6, 74⟩,
  ⟨831, 546, 3, 6, 74⟩,
  ⟨831, 548, 3, 6, 74⟩,
  ⟨831, 549, 3, 8, 87⟩,
  ⟨831, 552, 3, 6, 74⟩,
  ⟨831, 553, 3, 8, 87⟩,
  ⟨831, 554, 3, 8, 87⟩,
  ⟨831, 768, 3, 5, 58⟩,
  ⟨831, 770, 3, 6, 74⟩,
  ⟨831, 772, 3, 6, 74⟩,
  ⟨831, 776, 3, 6, 74⟩,
  ⟨831, 778, 3, 8, 87⟩,
  ⟨831, 784, 3, 6, 74⟩,
  ⟨831, 786, 3, 8, 87⟩,
  ⟨831, 788, 3, 8, 87⟩,
  ⟨831, 800, 3, 5, 73⟩,
  ⟨831, 802, 3, 6, 86⟩,
  ⟨831, 804, 3, 6, 86⟩,
  ⟨831, 808, 3, 6, 86⟩,
  ⟨832, 64, 8, 6, 24⟩,
  ⟨832, 256, 8, 6, 24⟩,
  ⟨832, 320, 8, 8, 32⟩,
  ⟨832, 512, 6, 8, 24⟩,
  ⟨832, 576, 6, 8, 30⟩,
  ⟨832, 768, 6, 8, 30⟩,
  ⟨832, 832, 0, 8, 24⟩]

theorem erdos1011PriceS10A4L9Range831Keys : erdos1011PriceS10A4L9Range831Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range831Domain 831 2 := by decide +kernel

theorem erdos1011PriceS10A4L9Range831Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range831Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range831 {R J : Nat}
    (hR : 831 ≤ R ∧ R < 833) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range831Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range831Keys erdos1011PriceS10A4L9Range831Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range831
