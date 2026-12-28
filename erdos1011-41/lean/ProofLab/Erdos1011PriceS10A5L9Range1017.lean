import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range1017Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range1017Table : List Erdos1011PriceWitness := [
  ⟨1017, 1, 4, 2, 32⟩,
  ⟨1017, 8, 4, 2, 32⟩,
  ⟨1017, 9, 3, 4, 56⟩,
  ⟨1017, 16, 4, 4, 32⟩,
  ⟨1017, 17, 3, 5, 58⟩,
  ⟨1017, 32, 4, 4, 32⟩,
  ⟨1017, 33, 3, 5, 58⟩,
  ⟨1017, 40, 3, 5, 58⟩,
  ⟨1017, 41, 3, 5, 73⟩,
  ⟨1017, 64, 4, 4, 32⟩,
  ⟨1017, 65, 3, 5, 58⟩,
  ⟨1017, 72, 3, 5, 58⟩,
  ⟨1017, 73, 3, 5, 73⟩,
  ⟨1017, 80, 3, 5, 58⟩,
  ⟨1017, 81, 3, 6, 75⟩,
  ⟨1017, 128, 4, 4, 32⟩,
  ⟨1017, 129, 3, 5, 58⟩,
  ⟨1017, 136, 3, 5, 58⟩,
  ⟨1017, 137, 3, 5, 73⟩,
  ⟨1017, 144, 3, 5, 58⟩,
  ⟨1017, 145, 3, 6, 75⟩,
  ⟨1017, 160, 3, 5, 58⟩,
  ⟨1017, 161, 3, 6, 75⟩,
  ⟨1017, 168, 3, 6, 75⟩,
  ⟨1017, 169, 3, 7, 87⟩,
  ⟨1017, 256, 4, 4, 32⟩,
  ⟨1017, 264, 3, 5, 58⟩,
  ⟨1017, 272, 3, 5, 58⟩,
  ⟨1017, 288, 3, 5, 58⟩,
  ⟨1017, 296, 3, 6, 75⟩,
  ⟨1017, 320, 3, 5, 58⟩,
  ⟨1017, 328, 3, 6, 75⟩,
  ⟨1017, 336, 3, 7, 76⟩,
  ⟨1017, 512, 4, 4, 32⟩,
  ⟨1017, 513, 3, 5, 58⟩,
  ⟨1017, 520, 3, 5, 58⟩,
  ⟨1017, 521, 3, 5, 73⟩,
  ⟨1017, 528, 3, 5, 58⟩,
  ⟨1017, 529, 3, 6, 76⟩,
  ⟨1017, 544, 3, 5, 58⟩,
  ⟨1017, 545, 3, 6, 75⟩,
  ⟨1017, 552, 3, 6, 76⟩,
  ⟨1017, 553, 3, 7, 87⟩,
  ⟨1017, 576, 3, 5, 58⟩,
  ⟨1017, 577, 3, 6, 75⟩,
  ⟨1017, 584, 3, 6, 75⟩,
  ⟨1017, 585, 3, 7, 87⟩,
  ⟨1017, 592, 3, 7, 76⟩,
  ⟨1017, 593, 3, 8, 89⟩,
  ⟨1017, 640, 3, 5, 58⟩,
  ⟨1017, 641, 3, 6, 76⟩,
  ⟨1017, 648, 3, 6, 75⟩,
  ⟨1017, 649, 3, 7, 87⟩,
  ⟨1017, 656, 3, 6, 76⟩,
  ⟨1017, 657, 3, 8, 89⟩,
  ⟨1017, 672, 3, 7, 76⟩,
  ⟨1017, 673, 3, 8, 89⟩,
  ⟨1017, 680, 3, 8, 89⟩,
  ⟨1017, 681, 3, 8, 97⟩,
  ⟨1017, 768, 3, 5, 58⟩,
  ⟨1017, 776, 3, 6, 76⟩,
  ⟨1017, 784, 3, 7, 76⟩,
  ⟨1017, 800, 3, 6, 76⟩,
  ⟨1017, 808, 3, 8, 89⟩,
  ⟨1017, 832, 3, 7, 76⟩,
  ⟨1017, 840, 3, 8, 89⟩,
  ⟨1017, 848, 3, 8, 90⟩]

theorem erdos1011PriceS10A5L9Range1017Keys : erdos1011PriceS10A5L9Range1017Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range1017Domain 1017 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range1017Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range1017Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range1017 {R J : Nat}
    (hR : 1017 ≤ R ∧ R < 1018) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range1017Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range1017Keys erdos1011PriceS10A5L9Range1017Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range1017
