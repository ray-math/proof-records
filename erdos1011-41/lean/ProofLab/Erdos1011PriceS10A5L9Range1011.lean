import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range1011Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range1011Table : List Erdos1011PriceWitness := [
  ⟨1011, 1, 4, 4, 32⟩,
  ⟨1011, 2, 4, 2, 32⟩,
  ⟨1011, 16, 4, 2, 32⟩,
  ⟨1011, 17, 3, 5, 58⟩,
  ⟨1011, 18, 3, 4, 56⟩,
  ⟨1011, 32, 4, 4, 32⟩,
  ⟨1011, 33, 3, 5, 58⟩,
  ⟨1011, 34, 3, 5, 58⟩,
  ⟨1011, 64, 4, 4, 32⟩,
  ⟨1011, 65, 3, 5, 58⟩,
  ⟨1011, 66, 3, 5, 58⟩,
  ⟨1011, 80, 3, 5, 58⟩,
  ⟨1011, 81, 3, 6, 75⟩,
  ⟨1011, 82, 3, 5, 73⟩,
  ⟨1011, 128, 4, 4, 32⟩,
  ⟨1011, 129, 3, 5, 58⟩,
  ⟨1011, 130, 3, 5, 58⟩,
  ⟨1011, 144, 3, 5, 58⟩,
  ⟨1011, 145, 3, 6, 75⟩,
  ⟨1011, 146, 3, 5, 73⟩,
  ⟨1011, 160, 3, 5, 58⟩,
  ⟨1011, 161, 3, 7, 76⟩,
  ⟨1011, 162, 3, 6, 75⟩,
  ⟨1011, 256, 4, 4, 32⟩,
  ⟨1011, 258, 3, 5, 58⟩,
  ⟨1011, 272, 3, 5, 58⟩,
  ⟨1011, 274, 3, 5, 73⟩,
  ⟨1011, 288, 3, 5, 58⟩,
  ⟨1011, 290, 3, 6, 75⟩,
  ⟨1011, 320, 3, 5, 58⟩,
  ⟨1011, 322, 3, 6, 75⟩,
  ⟨1011, 336, 3, 6, 75⟩,
  ⟨1011, 338, 3, 7, 87⟩,
  ⟨1011, 512, 4, 4, 32⟩,
  ⟨1011, 513, 3, 5, 58⟩,
  ⟨1011, 514, 3, 5, 58⟩,
  ⟨1011, 528, 3, 5, 58⟩,
  ⟨1011, 529, 3, 6, 76⟩,
  ⟨1011, 530, 3, 5, 73⟩,
  ⟨1011, 544, 3, 5, 58⟩,
  ⟨1011, 545, 3, 7, 76⟩,
  ⟨1011, 546, 3, 6, 76⟩,
  ⟨1011, 576, 3, 5, 58⟩,
  ⟨1011, 577, 3, 6, 76⟩,
  ⟨1011, 578, 3, 6, 75⟩,
  ⟨1011, 592, 3, 6, 76⟩,
  ⟨1011, 593, 3, 8, 89⟩,
  ⟨1011, 594, 3, 7, 87⟩,
  ⟨1011, 640, 3, 5, 58⟩,
  ⟨1011, 641, 3, 7, 76⟩,
  ⟨1011, 642, 3, 6, 75⟩,
  ⟨1011, 656, 3, 6, 75⟩,
  ⟨1011, 657, 3, 8, 89⟩,
  ⟨1011, 658, 3, 7, 87⟩,
  ⟨1011, 672, 3, 7, 76⟩,
  ⟨1011, 673, 3, 8, 90⟩,
  ⟨1011, 674, 3, 8, 89⟩,
  ⟨1011, 768, 3, 5, 58⟩,
  ⟨1011, 770, 3, 6, 76⟩,
  ⟨1011, 784, 3, 6, 75⟩,
  ⟨1011, 786, 3, 7, 87⟩,
  ⟨1011, 800, 3, 6, 76⟩,
  ⟨1011, 802, 3, 8, 89⟩,
  ⟨1011, 832, 3, 7, 76⟩,
  ⟨1011, 834, 3, 8, 89⟩,
  ⟨1011, 848, 3, 8, 89⟩,
  ⟨1011, 850, 3, 8, 97⟩]

theorem erdos1011PriceS10A5L9Range1011Keys : erdos1011PriceS10A5L9Range1011Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range1011Domain 1011 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range1011Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range1011Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range1011 {R J : Nat}
    (hR : 1011 ≤ R ∧ R < 1012) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range1011Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range1011Keys erdos1011PriceS10A5L9Range1011Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range1011
